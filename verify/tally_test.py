"""Use literal set addition to test the census without the blowup formula."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import gcd
from random import Random
import json
from amount_test import laws
from capsule_test import run
from certify import check, lp_check
from tally import Spec, tariff, concatenate


def append(p,q):
    # Characteristic vectors are little-endian. Each one-bit in the
    # second factor gives one translation of the entire first set.
    out=0
    while q:
        b=q&-q
        q-=b
        out|=p<<(b.bit_length()-1)
    return out


def many(mask,h,m):
    while m:
        b=(m+1)//2
        mask|=mask<<(h*b)
        m-=b
    return mask


def abstract(s,positive,negative,c):
    p=tariff(s)
    A,B=s.ca,s.cb
    U=A*B
    g=gcd(A,B)
    H=4*U+g
    coin,loss=laws(s,H)
    one=sum(1<<i for i in range(H) if coin[i] and loss[H-i])
    m=positive+negative+U
    V=m*H
    x,y,Z=p.tail(V,m)
    cases=1
    for _ in range(m-positive):cases=append(cases,one)
    for _ in range(positive):cases=append(cases,one|1<<H)
    done=many(many(cases,A,x),B,y)
    truth=done.bit_count()
    best=done.bit_length()-1
    check(Z-best==p.sigma*(m-positive),"top shift")
    check(truth==p.count(V,positive),"size")
    check(p.read(V,truth)==positive,"decode")
    check((truth>>p.bit)&1==positive%2,"specified bit")
    # Independently recover both exceptional sets from attainable sums.
    head={i for i in range(0,U,g) if not done>>i&1}
    end={i for i in range(0,U,g) if not done>>(best-i)&1}
    check(head==p.bottom and end==p.high,"measured holes")
    full=((1<<(best+g))-1)//((1<<g)-1)
    for i in head:full^=1<<i
    for i in end:full^=1<<(best-i)
    check(full==done,"interior")
    c["set_tests"]+=1
    c["gcd_above_one"]+=g>1
    c["hole_reduction"]+=len(end)<sum(not loss[i] for i in range(0,U,g))
    c["second_or_higher_bit"]+=p.bit>0
    c["literal_parity_differs"]+=truth%2!=positive%2
    c["positions"]+=done.bit_length()


def actual(s,batch,c):
    yes=((1,1,1),(1,-1,1))
    no=((1,1,1),(-1,-1,-1))
    a=concatenate(s,1,2,[yes if b else no for b in batch])
    raw=a.raw(True)
    points=a.point(True)
    x,y,Z=a.tail
    W=Z-a.rates.sigma*(s.ca*s.cb+batch.count(False))
    check(lp_check(raw,*points)["value"]==Z,"whole upper")
    check(lp_check(a.raw(),*a.point())["value"]==Z,"same upper")
    c["words"]+=1
    c["vertices"]+=2
    c["objects"]+=len(raw.size)
    prices=tariff(s)
    check(prices.read(a.V,prices.count(a.V,sum(batch)))==sum(batch),"read")
    marks=[(1,) if b else None for b in batch]
    probes={0,1,s.ca*x,W-s.ca*x,W-1,W-prices.unit,W-s.ca*s.cb,W,W+1}
    probes.update(W-i for i in sorted(prices.high)[:2])
    for j,t in enumerate(prices.sums):
        if t and len(t)>1:
            probes.add(W-j)
            c["needs_two"]+=1
            break
    for z in sorted(probes):
        ok=0<=z<=W and z%prices.unit==0 and z not in prices.bottom and W-z not in prices.high
        try:
            point=a.execute(marks,z)
        except ValueError:
            check(not ok,"wrong rejection")
            c["denied"]+=1
            continue
        check(ok,"should have rejected")
        run(raw,*point,c)
        if z==W:run(a.raw(),*point,c)
    return dict(sizes=(s.a,s.b),fees=(s.ca,s.cb),Z=Z,W=W,capacity=raw.capacity,
                jobs=len(raw.size),count=prices.count(a.V,sum(batch)),bit=prices.bit,
                true_inputs=sum(batch),input_count=len(batch))


def go(full):
    c=Counter()
    rng=Random(338733)
    sizes=[(a,b) for b in range(2,7 if full else 4) for a in range(1,b)]
    for a,b in sizes:
        for A,B in product(range(1,7 if full else 4),repeat=2):
            s=Spec(a,b,A,B)
            for k in ([0,1,2,rng.randrange(3,7)] if full else [0,1]):
                abstract(s,k,rng.randrange(3),c)
    # Removing the extra contradictions changes the set. In this
    # example the spread 2 from the optimum needs two losing components.
    coin,loss=laws(Spec(1,3,4,3),50)
    a=sum(1<<k for k in range(50) if coin[k] and loss[50-k])
    b=append(a,a)
    check(a.bit_length()==48 and (a>>45)&1==0 and (b>>92)&1==1,"padding mutation")
    c["padding_mutations"]=1
    cases=[(Spec(),(True,False))]
    if full:
        cases+=[(Spec(1,2,1,2),(True,True)),(Spec(1,2,3,2),(False,True)),(Spec(1,3,4,3),(True,False))]
    rows=[actual(s,batch,c) for s,batch in cases]
    return dict(result="PASS",counts=c,examples=rows)


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--full",action="store_true")
    print(json.dumps(go(parser.parse_args().full),indent=2,sort_keys=True))
