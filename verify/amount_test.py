"""Independent arithmetic and witness verification for all attainable amounts.

Two unbounded coin DPs and one bounded subset-sum DP, all in integer units.
The latter uses the actual issued suffix. The solver checks the complete
lower set by concatenating proven runs, plus explicit one-by-one executions.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import gcd
import json
from amounts import Spec, build_amounts, canonical, money
from capsule_test import run
from certify import check, endpoints, lp_check


def table(A,B,z):
    D=bytearray(z+1)
    D[0]=1
    for c in (A,B):
        for k in range(c,z+1):
            D[k]|=D[k-c]
    return D


def laws(s,z):
    g=gcd(s.a,s.b)
    a,b=s.a//g,s.b//g
    D=gcd(b*s.ca,a*s.cb)
    p,q=table(s.ca,D,z*a),table(s.cb,D,z*b)
    coin=table(s.ca,s.cb,z)
    loss=bytearray(u&v for u,v in zip(p[::a],q[::b],strict=True))
    return coin,loss


def arithmetic(s,c):
    g=gcd(s.ca,s.cb)
    U=s.ca*s.cb
    end=6*U
    coin,loss=laws(s,end)
    small,big,rep=canonical(s)
    check(small=={i for i in range(0,end+1,g) if not coin[i]},"low insertions")
    check(big=={i for i in range(0,end+1,g) if not loss[i]},"high insertions")
    for d in range(end+1):
        v=money(s,d)
        check((v is not None)==bool(coin[d]),"coin criterion")
        if v is not None:check(0<=v[1]<s.ca and v[0]>=0 and
                               d==v[0]*s.ca+v[1]*s.cb,"explicit coins")
        if d>0 and loss[d]:
            r=rep[d%s.ca]
            check(r and r<=d and (d-r)%s.ca==0 and loss[r],"finite generators")
    for Z in (end,2*U,3*U+g):
        k=sum(p&q for p,q in zip(coin[:Z],loss[Z:0:-1],strict=True))
        check(k+len(small)+len(big)==Z//g,"two genera")
    c["arithmetic"]+=1
    c["coins"]+=end+1
    c["tables_with_holes"]+=bool(big)
    c["strictly_more_than_coins"]+=small!=big


def sums(actual):
    # Binary grouping by actual fees. Every independent tail job can be
    # skipped or retained, and the address can always be zero.
    bit=1
    for v,n in Counter(actual).items():
        k=1
        while n>0:
            use=min(n,k)
            n-=use
            bit|=bit<<(use*v)
            k*=2
    return bit


def choices(N,x,c):
    H,Z=N.H,N.Z
    coin,loss=laws(N.s,Z)
    b=N.base
    n=len(b.jobs)
    whole=N.raw(True)
    check(H>0 and Z>=2*H and whole.budget==whole.baseline-Z,"threshold")
    check(b.raw().word==whole.word[:2*n],"body")
    pos=list(zip(*endpoints(whole),strict=True))
    check(all(pos[k]==(2*k,2*k+1) and whole.size[k]<=whole.capacity
              for k in range(n,len(pos))),"tail is not serial")
    base={0}
    check(Z>=2*N.s.ca*N.s.cb and Z%N.unit==0,"large")
    for d in [*N.reps.values()]+([] if x is None else [0]):
        hit,home=N.use(d,x if d==0 else None)
        check(sum(whole.price[k] for k in hit)==H-d,"branch")
        run(b.raw(True),hit,home,d,c)
        base.add(H-d)
        c["alternatives"]+=bool(d)
    tail=sums(whole.price[n:])
    got=0
    for h in base:got|=tail<<h
    good=bytearray(p&q for p,q in zip(coin,reversed(loss),strict=True))
    good[-1]=int(x is not None)
    bits=got.to_bytes((Z+8)//8,"little")
    c["independently_assigned"]+=got.bit_count()
    c["amounts_scanned"]+=Z+1
    check(all(bool(bits[z//8]>>(z%8)&1)==bool(good[z]) for z in range(Z+1)),
          "subset sums of certified executions")
    count=got.bit_count()
    check(count+N.genus==Z//N.unit+int(x is not None),"gap count")
    check(count%2==int(x is not None),"parity")
    check(all(N.accepts_below(z)==bool(good[z]) for z in range(Z)),"arithmetic predicate")
    c["holes"]+=N.genus
    c["negative_inputs"]+=x is None
    c["instances"]+=1
    return good


def example(v,L,s,c,detail,all_lower=False):
    models=[r for r in product((0,1),repeat=v)
            if all(any(r[abs(i)-1]==int(i>0) for i in row) for row in L)]
    x=models[0] if models else None
    N=build_amounts(v,L,s)
    ok=choices(N,x,c)
    F=N.raw(True)
    for t in (False,True):
        p=N.point(t)
        if t:
            check(p[0]==u,"different primal points")
        else:u=p[0]
        check(lp_check(N.raw(t),*p)['value']==N.Z,"LP")
        c["rank_and_optimum"]+=1
    Z=N.Z
    cap=N.X*s.ca
    targets=(range(Z+1) if all_lower else sorted({n for i in (0,Z//2,cap,Z-cap,Z)
               for n in range(i-2,i+3)}|{Z-r for r in N.reps.values()}|
               {Z-r-s.ca for r in N.reps.values()}|set(N.bottom)|{Z-d for d in N.top}))
    for z in targets:
        if not 0<=z<=Z:continue
        if ok[z]:
            run(F,*N.schedule(z,x),c)
            c['individual']+=1
        elif z<Z:
            try:N.schedule(z,x)
            except ValueError:pass
            else:raise AssertionError("missed hole")
    detail.append(dict(a=s.a,b=s.b,A=s.ca,B=s.cb,C=F.capacity,v=v,clauses=len(L),
                       sat=x is not None,delta=list(N.reps.values()),base=N.H,Z=N.Z,
                       low=sorted(N.bottom),high=sorted(N.top),gcd=N.unit,
                       count=sum(ok),objects=len(F.size)))


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--full",action="store_true")
    a=p.parse_args()
    count=Counter()
    for b in range(2,9 if a.full else 5):
        for d,A,B in product(range(1,b),range(1,12 if a.full else 5),range(1,12 if a.full else 5)):
            arithmetic(Spec(d,b,A,B),count)
    data=[]
    specs=[Spec(),Spec(1,2,1,2),Spec(1,2,3,2),Spec(2,3,2,3),Spec(2,3,4,5)]
    if a.full:
        specs += [Spec(4,6,4,5),Spec(2,3,1,1),Spec(1,2,2,3),Spec(2,4,6,4),
                  Spec(1,3,2,4),Spec(3,4,2,3),Spec(2,5,3,1),Spec(1,3,4,2)]
    for s in specs:
        example(0,(),s,count,data,a.full and s in [Spec(),Spec(1,2,3,2)])
        if a.full or s==Spec():
            example(1,((1,1,1),(-1,-1,-1)),s,count,data)
        if a.full:
            example(2,((-1,2,2),(1,-2,-2)),s,count,data)
    print(json.dumps(dict(result="PASS",counts=count,examples=data),indent=2,sort_keys=True))


if __name__=="__main__":
    main()
