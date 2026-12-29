"""Realize every arithmetically possible smaller bill saving on a single word.

The family consults a SAT assignment only when asked for the top. Each
alternative prefix keeps almost all red lists unchanged, with a different
list of blue jobs in one component. Ticks of gcd(X,Y) days and short direct
profiles reduce constants in this implementation.
"""
from collections import Counter
from dataclasses import dataclass, replace
from math import gcd
from functools import cached_property
from capsule import Spec, Job, Raw, check
from capsigma import Pre, multiply, unlock, assemble
from spectrum import witness, synth, verify, solve_linear


def money(s,z):
    if z<0:return None
    # Fewer than A copies of the large fee suffice if representable.
    p=solve_linear(s.cb,s.ca,z)
    if p is not None and p[1]>=0:return p[1],p[0]
    return None


def canonical(s):
    """Finite exceptional sets and the least positive loss per residue."""
    U=s.ca*s.cb
    step=gcd(s.ca,s.cb)
    bottom=set()
    top=set()
    reps={}
    for n in range(step,U+1,step):
        if money(s,n) is None:bottom.add(n)
        if witness(s,n) is None:top.add(n)
        else:reps.setdefault(n%s.ca,n)
    check(len(reps)==s.ca//step and top<=bottom,"conductor")
    return frozenset(bottom),frozenset(top),reps


def quick(s,d):
    # Common starts suffice if positive jobs cover the full negative duration
    # and volume. Retain an unmatched last load in every case.
    g=gcd(s.x,s.y)
    p,q=s.x//g,s.y//g
    for cap in range(1,13):
        for u in range(-cap,cap+1):
            if (d-s.ca*u)%s.cb:continue
            v=(d-s.ca*u)//s.cb
            if abs(u)+abs(v)!=cap:continue
            P,Q=max(p if u>0 else 0,q if v>0 else 0),max(p if u<0 else 0,q if v<0 else 0)
            if P<Q or s.a*u+s.b*v<0 or (P==Q and s.a*u+s.b*v==0):continue
            return [(0,p,s.a,u>0)]*abs(u)+[(0,q,s.b,v>0)]*abs(v)
    return None


def layer(s,d):
    p=quick(s,d)
    if p is None:
        a=synth(s,d)
        verify(a)
        p=[(i,j,c,r>0) for i,j,c,r,n in a.jobs() for _ in range(n)]
    T=max(j for i,j,c,r in p)
    step=gcd(s.x,s.y)
    a=[0]*(T+1)
    bill=0
    for i,j,c,r in p:
        sign=1 if r else -1
        check(0<=i<j and (j-i)*step*c==s.a*s.b*s.cost(c),"clock")
        a[i]+=sign*c
        a[j]-=sign*c
        bill+=sign*s.cost(c)
    for i in range(T):a[i+1]+=a[i]
    check(min(a)>=0 and a[-2]>0 and a[-1]==0 and bill==d,"local alternatives")
    return p,T


@dataclass(frozen=True)
class Change:
    delta: int


def layout(s,rep):
    layers={d:layer(s,d) for d in rep}
    T=max(t for p,t in layers.values())
    runs=[(d,i+T-t,j+T-t,c,r) for d,(p,t) in layers.items() for i,j,c,r in p]
    plans={d:{k for k,(r,*_,red) in enumerate(runs) if red!=(d==r)}
           for d in [0,*rep]}
    counts={d:multiply(Counter(runs[k][3] for k in p),s) for d,p in plans.items()}
    fa,fb=map(max,zip(*counts.values()))
    pa,pb=counts[0]
    Q=Pre(Change(min(rep)),fa+pa+2,fb+pb+2,fa,fb)
    return Q,runs,T,plans


def prefix(s,K,Q,runs,T,plans):
    L,a,b=s.L,s.a,s.b
    step=gcd(s.x,s.y)
    end=(K-1)*L
    split=end-Q.fb*L
    pool=split-Q.fa*L
    left=(Q.A-Q.fa)*L
    check(K>=Q.A+Q.B+1 and left>=2*L and pool-left>=2*L,"shelves")
    J=[Job((i*step,2),(j*step,3 if j==T else 2),c,"long",d,k,-3)
       for k,(d,i,j,c,red) in enumerate(runs)]
    homes={}
    for d,P in plans.items():
        n={a:pool,b:split}
        home=[end]*len(runs)
        for k in sorted(P):
            c=J[k].d
            home[k]=n[c]
            n[c]+=c
        check(n[a]<=split and n[b]<=end,"reserve")
        homes[d]=home
    g=gcd(a,b)
    i=(-pow(s.h,-1,s.m))%s.m
    j=(L-g-i*a)//b
    ea,eb=s.m+i,j
    check(a*ea+b*eb==2*L-g and ea>=s.m+1 and 0<=eb<s.h,"early amount")
    for t in range(T):
        last=t+1==T
        holes={}
        for d,P in plans.items():
            busy={homes[d][k] for k in P if runs[k][1]<=t<runs[k][2]}
            holes[d]={a:[u for u in range(pool,split,a) if u not in busy],
                      b:[u for u in range(split,end,b) if u not in busy]}
        for c,area,e in [(a,left,ea),(b,pool-left,eb)]:
            count=area//c+len(holes[0][c])
            J.extend(Job((t*step,2),((t+1)*step,0 if k<e else 3 if last else 2),
                         c,"early" if k<e else "fill",0,k,-3) for k in range(count))
            for d in plans:
                m=count-len(holes[d][c])
                check(m*c>=2*L,"not enough common tickets")
                if last and d:
                    if c==a:
                        outside=[k*a for k in range(e)]+[2*L+k*a for k in range(m-e)]
                    else:
                        outside=[2*L-(k+1)*b for k in range(e)]+[pool-(k+1)*b for k in range(m-e)]
                else:
                    outside=[k*a if c==a else pool-(k+1)*b for k in range(m)]
                homes[d].extend(outside+holes[d][c])
        for h in range(s.h):
            J.append(Job((t*step,3),((t+1)*step,2 if last else 1),b,"spare",0,h,-3))
            for d in plans:homes[d].append(end+h*b)
    keep={d:p|set(range(len(runs),len(J))) for d,p in plans.items()}
    check(all(len(m)==len(J) for m in homes.values()),"address array")
    return J,keep,homes,T*step

@dataclass
class Amounts:
    s: Spec
    base: object
    keeps: dict
    addresses: dict
    bottom: frozenset
    top: frozenset
    reps: dict
    X: int
    Y: int
    Z: int

    @property
    def H(self):return self.base.target

    @property
    def genus(self):return len(self.bottom)+len(self.top)

    @property
    def unit(self):return gcd(self.s.ca,self.s.cb)

    @cached_property
    def priceWord(self):
        r=self.base.raw()
        c=len(r.size)
        size=r.size+(self.s.a,)*self.X+(self.s.b,)*self.Y
        price=tuple(map(self.s.cost,size))
        tail=tuple(i for i in range(c,len(size)) for _ in range(2))
        return Raw(r.capacity,r.word+tail,size,price,False,2*sum(price)-self.Z)

    def raw(self,forced=False):
        return replace(self.priceWord,forced=forced)

    def accepts_below(self,z):
        return (0<=z<self.Z and z%self.unit==0 and z not in self.bottom
                and self.Z-z not in self.top)

    def point(self,forced=False):
        x,u,y,r=self.base.lp(forced)
        n=len(x)
        raw=self.priceWord
        return (x+list(raw.size[n:]), u+[0]*(2*(self.X+self.Y)),
                y+[r*f//d for d,f in zip(raw.size[n:],raw.price[n:],strict=True)],r)

    def use(self,d,x=None):
        flag=-1 if d else 1
        a=replace(self.base,Q=replace(self.base.Q,P=Change(d)),
                  keep={flag:self.keeps[d]},homes={flag:self.addresses[d]})
        check(bool(d)==(x is None),"assignment only at top")
        hit,home,loss=a.schedule(x)
        check(loss==d,"wrong component")
        return hit,home

    def schedule(self,z,x=None):
        # No assignment is required or inspected at any of the lower values.
        n=len(self.base.jobs)
        if z==self.Z:
            hit,home=self.use(0,x)
            m,l=self.X,self.Y
        elif not self.accepts_below(z):
            raise ValueError("unattainable by arithmetic")
        elif self.Z-z<=self.X*self.s.ca:
            d=self.reps[(self.Z-z)%self.s.ca]
            hit,home=self.use(d)
            m,l=self.X-(self.Z-z-d)//self.s.ca,self.Y
        else:
            hit,home=set(),[0]*n
            m,l=money(self.s,z)
        check(0<=m<=self.X and 0<=l<=self.Y,"tail amount")
        hit.update(range(n,n+m))
        hit.update(range(n+self.X,n+self.X+l))
        return hit,home+[0]*(self.X+self.Y),self.Z-z


def build_amounts(v,clauses,s=Spec(),Z=None):
    clauses=tuple(clauses)
    bottom,top,rep=canonical(s)
    design=layout(s,rep.values())
    F=unlock(v,clauses,design[0].pad)
    return issued(v,clauses,s,Z,F,bottom,top,rep,design)


def issued(v,clauses,s,Z,F,bottom,top,rep,design):
    Q,runs,T,plans=design
    J,keep,home,U=prefix(s,F.bands,Q,runs,T,plans)
    base=assemble(v,clauses,s,Q,F,J,{1:keep[0]},{1:home[0]},U)
    H=base.target
    # The manuscript and Lean use higher, formula-independent bounds as well.
    unit=gcd(s.ca,s.cb)
    if Z is None:
        Z=unit*(2*((H+unit-1)//unit+2*s.ca*s.cb//unit)+len(bottom)+len(top))
    check(Z%unit==0 and Z>=2*(H+2*s.ca*s.cb),"prescribed target")
    v0=solve_linear(s.cb,s.ca,Z-H)[0]
    y=s.ca+v0
    x=(Z-H-s.cb*y)//s.ca
    check(x*s.ca+y*s.cb+H==Z and x*s.ca>=Z-x*s.ca and y>=s.ca,"tail dimensions")
    return Amounts(s,base,keep,home,bottom,top,rep,x,y,Z)
