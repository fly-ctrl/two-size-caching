"""Single-order instances and whole plans for all fees on one side.

Uses the two-name body of capsigma and a single front layer of mixed sizes.
Prices A,B are integers in a common unit. The word is constant in each
of the three regions b*A > a*B, b*A < a*B and b*A == a*B.
"""
from collections import Counter
from dataclasses import dataclass, replace
from math import gcd
from capsule import Formula, Spec, Job, check
from capsigma import Model, Pre, assemble, unlock, assign


def code(s):
    return int(s.x>s.y)-int(s.x<s.y)


def delta(s):
    return min(s.ca, s.cb, abs(s.ca*s.m-s.cb*s.h)) if code(s) else s.ca


def expanded(s,v,triples):
    old = unlock(v,triples,0)
    # The duplicate in the positive switch pair is z, forcing a second
    # test of this name immediately after its first test.
    pos = ((0,0,1),)+old.pos
    def again(part):
        return tuple(c for c in part for _ in range(s.h))
    return Formula(old.v,again(old.neg),again(pos))


def prefix(s,K):
    L,a,b = s.L,s.a,s.b
    C = L*K
    i = (-pow(s.h,-1,s.m))%s.m
    j = (L-gcd(a,b)-a*i)//b
    check(0<=j<s.h and a*i+b*j==L-gcd(a,b), "early set")
    layer, end = [], C-L
    early, late, spare = 0,3,2
    for d, num, cut in ((a,2*s.m,s.m+i),(b,(K-3)*s.h,j)):
        layer.extend(Job((0,0),(1,early if k<cut else late),d,"head",0,k,-3)
                     for k in range(num))
    layer.extend(Job((0,1),(1,spare),b,"spare",0,k,-3) for k in range(s.h))
    def layout(skip):
        omit = next((k for k,r in enumerate(layer) if r.d==skip and r.end[1]==late),-1)
        check(bool(skip)==(omit>=0),"missing bypass")
        taken = set(range(len(layer)))-{omit}
        pos, first = [], 0
        left, right = 2*L, end
        eleft, eright = 0, 2*L
        for k,r in enumerate(layer):
            if r.end[1] == spare:
                addr = end + r.copy*b
            elif not skip:
                addr, first = first, first+r.d
            elif k == omit:
                addr = end
            elif r.end[1] == early:
                if r.d == a:addr,eleft = eleft,eleft+a
                else:addr=eright=eright-b
            else:
                if r.d == a:addr,left = left,left+a
                else:addr=right=right-b
            pos.append(addr)
        if skip:
            check(eleft+gcd(a,b)==eright and right-left==skip-gcd(a,b), "hole sizes")
        else:
            check(first==end,"layer")
        return taken,pos
    return layer,{d:layout(d) for d in (0,a,b)}


@dataclass
class Front:
    delta: int


class Canonical(Model):
    """Use Start.Setup.enter/release for the mixed prefix, including all ties."""
    def times(self,**opts):
        def key(row):
            tag,event,lead,i=row
            if self.jobs[i].test == -3:
                # Closings have event=0. Late jobs close in reverse.
                return tag,event,-i if event==0 and tag[1]>0 else i,i
            return row
        return sorted(map(key,super().times(**opts)))


@dataclass
class Rays:
    base: object
    plans: dict

    @property
    def s(self):
        return self.base.s

    @property
    def counts(self):
        s,F = self.s, self.base.F
        k = F.bands
        n = 3*(len(F.neg)+len(F.pos))
        return (2*s.m+(1+n*(s.h+1))*k*s.m,
                (k-2)*s.h+(2+n*(s.h+2))*k*s.h)

    def exact(self,x):
        return self.base.schedule(x)

    def abandon(self,d):
        q = self.base
        check(d in (q.s.a,q.s.b),"skip a real size")
        keep,addr = self.plans[d]
        return replace(q,Q=Pre(Front(q.s.cost(d)),0,0,0,0),keep={-1:keep},
                       homes={-1:addr}).schedule(None)

    def shift(self, *, fourth=False):
        q,s = self.base,self.s
        sign = code(s)
        check(sign!=0,"no separate handoff")
        ones = assign(q.F,q.v,q.triples,None)
        initial = (0,)+ones[1:]  # Both names false only until the one transfer.
        choices = [c[0] for c in q.F.options(ones)]
        g = 0 if sign>0 else len(q.F.neg)
        check(not fourth or sign>0, "fourth corner requires a positive side")
        choices[g] = 0 if sign>0 and not fourth else 1
        before = q.body.schedule(initial,choices,early_tail=True)
        after = q.body.schedule(ones,choices,early_tail=True)
        cut = next(j.start[0] for j in q.body.jobs if j.stage=="back" and j.test==3*g)
        hit = self.plans[0][0].copy()
        pos = []
        for i,j in enumerate(q.jobs):
            if j.test==-3:
                p = self.plans[0][1][i]
            elif j.test==-1 and j.column<=2:
                p = 0 if j.column==1 else s.L
                if j.copy < (s.h if j.column==1 else 2*s.h):
                    hit.add(i)
                    p += j.copy*s.b
            else:
                k = q.tail_ids[i]
                chosen,home,_ = before if j.start[0]<=q.seam+cut else after
                if k in chosen:hit.add(i)
                p = home[k]
            pos.append(p)
        if fourth:
            # The first marked selector is half full. Take all its m small jobs.
            # Shift all large addresses in column 2 by b. Use [L,L+a) for the return.
            seen = Counter()
            for i,j in enumerate(q.jobs):
                if j.test!=0:continue
                if j.stage=="first" and j.column==2*q.F.v+1 and j.copy==s.m-1:
                    check(i not in hit,"expected one debit")
                    hit.add(i)
                    pos[i]=(3*q.F.v+1)*s.L-s.a
                    seen["take"]+=1
                elif j.stage=="first" and j.column==2:
                    check(i in hit and pos[i]==s.L+s.b*j.copy,"column 2 is full")
                    if j.copy==2*s.h-1:
                        hit.remove(i)
                        pos[i]=s.L
                        seen["drop"]+=1
                    pos[i]+=s.b
                elif j.stage=="back":
                    pos[i]=s.L
                    seen["return"]+=1
            check(seen=={"take":1,"drop":1,"return":1},"late repair")
            return hit,pos,(s.m-1)*s.ca-(s.h-1)*s.cb
        return hit,pos,abs(s.ca*s.m-s.cb*s.h)


def construction(v,triples,s=Spec()):
    triples = tuple(triples)
    F = expanded(s,v,triples)
    J, plans = prefix(s,F.bands)
    keep,pos = plans[0]
    N = assemble(v,triples,s,Pre(Front(0),0,0,0,0),F,J,{1:keep},{1:pos},1)
    return Rays(Canonical(**vars(N)),plans)
