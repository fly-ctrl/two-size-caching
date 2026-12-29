"""Compact two-size reduction. Variables and literal positions are zero-based.

One pair per variable and three active selector columns suffice. The selector
starts later at the first filter of each clause, even the first. After that
single handoff its columns have their usual ranks. No gap job is preselected.
"""
from dataclasses import dataclass
from model import Job, Raw, Spec
from certify import check


@dataclass(frozen=True)
class Formula:
    v: int
    neg: tuple
    pos: tuple

    def clauses(self):
        for sign, side in enumerate((self.neg, self.pos)):
            for lit in side:
                yield sign, lit

    def __post_init__(self):
        check(self.v >= 0, "negative variable count")
        for sign, lit in self.clauses():
            check(len(lit) == 3 and all(0 <= i < self.v for i in lit), "bad clause")

    def options(self, x):
        check(len(x)==self.v and all(i in (0,1) for i in x), "bad assignment")
        return [[j for j,i in enumerate(lit) if x[i]==sign]
                for sign,lit in self.clauses()]

    @property
    def width(self):
        return 2*self.v+3

    @property
    def bands(self):
        return 3*self.v+4


def switch(v, clauses):
    """Signed triples use +/- one-based indices. Return homogeneous triples
    and an explicit assignment violating only one of them.
    """
    check(v >= 0, "negative variable count")
    z=v+1
    rows=[(-z,-z,-z)]
    for k,(p,q,r) in enumerate(clauses):
        check(all(1<=abs(i)<=v for i in (p,q,r)), "bad signed triple")
        t=z+1+k
        rows.extend(((p,q,t),(-t,r,z)))
    V=z+len(clauses)
    def literal(i):
        return 2*(abs(i)-1)+int(i<0)
    neg=tuple((2*i,2*i+1,2*i+1) for i in range(V))
    pos=neg+tuple(tuple(map(literal,c)) for c in rows)
    return Formula(2*V,neg,pos), (1,0)*V


def profile(x,j):
    return tuple(w for y in x for w in (1+y,2-y)) + tuple(1+int(k==j) for k in range(3))


@dataclass
class Strip:
    F: Formula
    s: Spec
    jobs: list
    T: int

    @property
    def capacity(self):
        return self.s.L*self.F.bands

    @property
    def target(self):
        return self.T*self.capacity//(self.s.a*self.s.b)

    def times(self, *, wrong=False, early=False):
        def key(i,e):
            j=self.jobs[i]
            return ((j.start,j.end)[e], e if wrong else 1-e,
                    int((j.copy==0) != bool(e)) if not early else 0, i)
        # Ordinary opens first, copy zero closes first.
        return sorted(key(i,e) for i in range(len(self.jobs)) for e in range(2))

    def raw(self, forced=False, **opts):
        w=tuple(z[-1] for z in self.times(**opts))
        d=tuple(j.d for j in self.jobs)
        p=tuple(map(self.s.cost,d))
        return Raw(self.capacity,w,d,p,forced,2*sum(p)-self.target)

    def lp(self, forced=False):
        s,F=self.s,self.F
        A=tuple(k*s.L for k in profile((1,)*F.v,0))
        B=tuple(k*s.L for k in profile((0,)*F.v,2))
        V=(s.L+s.a,2*s.L-s.a)*F.v+(2*s.L,s.L,s.L)
        def picked(j):
            if j.stage=="back":
                return s.a
            volume={-1:A,-2:B}.get(j.test,V)[j.column-1]
            if j.stage=="first" and j.column==2*F.v+1+j.test%3:
                volume-=s.a
            return max(0,min(j.d,volume-j.copy*j.d))
        x=tuple(map(picked,self.jobs))
        u=[0]*(2*len(x))
        y=[0]*len(x)
        ts=self.times()
        for t,(prev,nxt) in enumerate(zip(ts,ts[1:])):
            a=nxt[0][0]-prev[0][0]
            u[t+int(forced)]=a
            if a and forced:
                check(nxt[1]==0,"a first event that does not close")
                y[nxt[-1]]+=a
        return x,u,y,s.a*s.b

    def schedule(self, x, choices=None, *, early_tail=False):
        """Return a hit set, a permanent home per job, and the predicted
        additional fees for each chosen position carrying a false literal.
        If early_tail is true the last small layer already has the final
        anchor's profile, as in Twin.Pledge. Both versions use the same word.
        """
        F,s=self.F,self.s
        op=F.options(x)
        if choices is None:
            choices=tuple(c[0] if c else 0 for c in op)
        check(len(choices)==len(op) and all(0<=t<3 for t in choices),"bad selectors")
        tail=(0,)*F.v if early_tail else x
        rows=[profile(x,t) for t in choices]+[profile(tail,2)]
        rows={**dict(enumerate(rows)),-1:profile((1,)*F.v,0),-2:profile((0,)*F.v,2)}
        origin={k:[sum(r[:i])*s.L for i in range(len(r))] for k,r in rows.items()}
        loss=[]
        for k,(sign,lit) in enumerate(F.clauses()):
            for t,var in enumerate(lit):
                i=2*var+sign
                j=2*F.v+t
                loss.append((i,j) if x[var]!=sign and choices[k]==t
                            else (i,) if x[var]!=sign else (j,))
        chosen=set()
        home=[]
        for ident,e in enumerate(self.jobs):
            k=e.test if e.test<0 else e.test//3
            i=e.column-1
            if e.stage=="back":
                u=loss[e.test][0]
                chosen.add(ident)
                home.append(origin[k][u]+rows[k][u]*s.L-s.a)
                continue
            w=rows[k][i]*s.L
            if e.stage=="first" and i in loss[e.test]:
                w-=s.a
            check(w>0 and w%e.d==0,"nonintegral band plan")
            off=origin[k][i]
            if e.d*e.copy<w:
                chosen.add(ident)
                off+=e.d*e.copy
            home.append(off)
        return chosen,home,sum(len(g)-1 for g in loss)*s.ca


def build(F,s=Spec(),*,depth=None,extra=False,reset=True):
    """The optional flags produce deliberately modified controls only."""
    J=[]
    v,n=F.v,F.width
    t=0
    def group(l,r,d,k,stage,i,c,start=None):
        J.extend(Job((l,i+1 if start is None else start),(r,i+1),d,stage,i+1,j,k)
                 for j in range(c))
    def plain(k,small,anchor=None,shift=False):
        nonlocal t
        r=t+(s.x if small else s.y)
        for i in range(n):
            c=(anchor[i] if anchor else 2)*(s.m if small else s.h)
            j=i+1+(3 if shift and i>=2*v else 0)
            group(t,r,s.a if small else s.b,k,"small" if small else "big",i,c,j)
        t=r
    plain(-1,False,profile((1,)*v,0))
    for u,(sign,lit) in enumerate(F.clauses()):
        for j,var in enumerate(lit):
            k=3*u+j
            for z in range(s.h if depth is None else depth):
                plain(k,True,shift=reset and j==0 and z==0)
                plain(k,False)
            end=t+s.x+s.y
            for layer in (0,1):
                for i in range(n):
                    hit=i in (2*var+sign,2*v+j)
                    mid=t+(s.x if hit else s.y)
                    if not layer:
                        group(t,mid,s.a if hit else s.b,k,"first",i,2*s.m-1 if hit else 2*s.h)
                    else:
                        group(mid,end,s.b if hit else s.a,k,"last",i,2*s.h if hit else 2*s.m)
            J.extend(Job((t,n+1),(t+s.x,0),s.a,"back",0,i,k) for i in range(1+int(extra)))
            t=end
            plain(k,False)
    plain(3*(len(F.neg)+len(F.pos)),True)
    plain(-2,False,profile((0,)*v,2))
    return Strip(F,s,J,t)
