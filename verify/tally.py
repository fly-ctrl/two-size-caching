"""A single physical word whose count of distinct savings encodes a SAT census.

Frequencies and the combined target use the same calibration as Twin.Tally.
Individual formula words are the compact version in amounts.py. The API
does not need to decide any formula to emit the data or the LP witness.
"""
from dataclasses import dataclass, replace
from functools import cached_property, lru_cache
from math import gcd
from amounts import Spec, Raw, build_amounts, canonical, money
from spectrum import witness, solve_linear
from certify import check


@dataclass(frozen=True)
class Parameters:
    s: Spec
    bottom: frozenset
    high: frozenset
    sigma: int
    sums: tuple

    @property
    def unit(self):return gcd(self.s.ca,self.s.cb)

    @property
    def slope(self):return self.sigma//self.unit

    @property
    def bit(self):return (self.slope & -self.slope).bit_length()-1

    @property
    def genus(self):return len(self.bottom)+len(self.high)

    def base(self,V):return 2*(V+2*self.s.ca*self.s.cb+1)

    def measure(self,V,m):
        return self.unit*((self.base(V)+m)*self.slope+self.genus-1)

    def count(self,V,q):return (self.base(V)+q)*self.slope

    def read(self,V,N):return N//self.slope-self.base(V)

    def tail(self,V,m):
        Z=self.measure(V,m)
        s=self.s
        y=s.ca+solve_linear(s.cb,s.ca,Z-V)[0]
        x=(Z-V-s.cb*y)//s.ca
        check(s.ca*x+s.cb*y+V==Z and s.ca*x>=V+s.cb*y and y>=s.ca,"tail")
        return x,y,Z


@lru_cache(maxsize=512)
def tariff(s):
    bottom,_,rep=canonical(s)
    sigma=min(rep.values())
    U=s.ca*s.cb
    best=[None]*(U+1)
    best[0]=()
    for i in range(1,U+1):
        if witness(s,i+sigma) is not None:
            for n in range(i,U+1):
                if best[n-i] is None:continue
                a=best[n-i]+(i,)
                if best[n] is None or len(a)<len(best[n]):best[n]=a
    high=frozenset(n for n in range(0,U+1,gcd(s.ca,s.cb)) if best[n] is None)
    check(U not in high,"conductor")
    return Parameters(s,bottom,high,sigma,tuple(best))


@dataclass(frozen=True)
class Census:
    s: Spec
    blocks: tuple

    @property
    def rates(self):return tariff(self.s)

    @property
    def V(self):return sum(n.Z for n in self.blocks)

    @property
    def tail(self):return self.rates.tail(self.V,len(self.blocks))

    @cached_property
    def sheet(self):
        s=self.s
        X,Y,Z=self.tail
        size=[]
        price=[]
        word=[]
        C=self.blocks[0].priceWord.capacity
        for n in self.blocks:
            a=n.priceWord
            check(a.capacity==C and n.s==s,"batch mismatch")
            word.extend(i+len(size) for i in a.word)
            size.extend(a.size)
            price.extend(a.price)
        word.extend(i for i in range(len(size),len(size)+X+Y) for _ in range(2))
        size.extend([s.a]*X+[s.b]*Y)
        price.extend([s.ca]*X+[s.cb]*Y)
        return Raw(C,tuple(word),tuple(size),tuple(price),False,2*sum(price)-Z)

    def raw(self,forced=False):return replace(self.sheet,forced=forced)

    def point(self,forced=False):
        x,y,u=[],[],[]
        scale=self.s.a*self.s.b
        for n in self.blocks:
            a,b,c,d=n.point(forced)
            check(scale==d,"scale")
            x.extend(a)
            y.extend(b)
            u.extend(c)
        tail=self.sheet.size[len(x):]
        x.extend(tail)
        y.extend([0]*(2*len(tail)))
        u.extend(scale*self.s.cost(t)//t for t in tail)
        return x,y,u,scale

    def execute(self,sat,z):
        """Explicit solution when witnesses for the positive blocks are given.

        The first AB negative blocks are the fixed contradictions. Other
        negative blocks are marked by None. No SAT oracle is called.
        """
        s=self.s
        U=s.ca*s.cb
        p=self.rates
        X,Y,Z=self.tail
        marks=(None,)*U+tuple(sat)
        check(len(marks)==len(self.blocks),"assignments")
        W=Z-p.sigma*marks.count(None)
        k=W-z
        if not (0<=z<=W and z%p.unit==0 and z not in p.bottom and k not in p.high):
            raise ValueError("amount excluded")
        if k>s.ca*X:
            u,v=money(s,z)
            gains=[0]*len(marks)
        else:
            gains=[b.Z-(p.sigma if j is None else 0)
                   for b,j in zip(self.blocks,marks,strict=True)]
            u,v=X,Y
            if k<U:
                for i,h in enumerate(p.sums[k]):gains[i]-=h
            else:
                t,w=money(s,k)
                u-=t
                v-=w
        check(0<=u<=X and 0<=v<=Y,"suffix")
        keep=set()
        addr=[]
        for m,h,f in zip(self.blocks,gains,marks,strict=True):
            I,B,_=m.schedule(h,f if h==m.Z else None)
            keep.update(i+len(addr) for i in I)
            addr.extend(B)
        c=len(addr)
        keep.update(range(c,c+u))
        keep.update(range(c+X,c+X+v))
        return keep,addr+[0]*(X+Y),Z-z


def concatenate(s,v,clauses,formulas):
    """Supply equally padded formulas on names 1 through v."""
    check(v>=1 and clauses>=2,"dimensions")
    bad=((1,1,1),)+((-1,-1,-1),)*(clauses-1)
    @lru_cache(maxsize=256)
    def compile_one(rows):
        check(len(rows)==clauses,"different sizes")
        return build_amounts(v,rows,s)
    blocks=(compile_one(bad),)*(s.ca*s.cb)
    return Census(s,blocks+tuple(compile_one(tuple(map(tuple,f))) for f in formulas))

