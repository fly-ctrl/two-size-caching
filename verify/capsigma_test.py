"""Recompute release schedules, LP certificates, fees, and home runs.

No supplied assignment in the NO branch. Includes the sharp-gap examples
where the two integer fees are coprime but a one-unit loss is impossible.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import gcd
import json
from capsigma import construct,assign,unlock,design,Spec,norm
from capsule_test import run
from certify import check,lp_check,endpoints


def coins(s):
    # Independent two-semigroup criterion, by an unbounded coin table.
    _,a,b=norm(s)
    D=gcd(b*s.ca,a*s.cb)
    def table(h,x):
        ok=[True]
        for k in range(1,h*min(s.ca,s.cb)+1):
            ok.append(any(k>=n and ok[k-n] for n in (D,x)))
        return ok
    A,B=table(a,s.ca),table(b,s.cb)
    return next(i for i in range(1,min(s.ca,s.cb)+1) if A[a*i] and B[b*i])


def signed(v,triples,stats):
    F=unlock(v,triples,0)
    base=list(product((0,1),repeat=v))
    expected={x for x in base if all(any(x[abs(i)-1]==(i>0) for i in row)
                                      for row in triples)}
    possible=set()
    for bits in product((0,1),repeat=F.v):
        if all(F.options(bits)):
            stats['models']+=1
            if not bits[0]:possible.add(bits[2:2*v+2:2])
    check(possible==expected,"source projection")
    z=assign(F,v,triples,None)
    check(z[0]==1 and all(F.options(z)),"fallback")
    for x in expected:
        z=assign(F,v,triples,x)
        check(z[0]==0 and all(F.options(z)),"true")
    stats['formulas']+=1
    return expected


def inspect(N,stats):
    S=N.s
    delta=coins(S)
    g=gcd(S.a,S.b)
    C=N.capacity
    check(delta==N.Q.P.delta,"currency")
    pre=sum(j.test==-3 for j in N.jobs)
    check(all((i<pre)==(j.test==-3) for i,j in enumerate(N.jobs)),"prefix order")
    early=sum(j.d for j in N.jobs if j.end==(N.seam,0))
    check(early==2*S.L-g,"first release")
    last={h:0 for h in (-1,1)}
    values={}
    for h in (-1,1):
        active=0
        saved=0
        for point,b,_,i in N.times():
            j=N.jobs[i]
            if i>=pre or i not in N.keep[h]:continue
            if b:saved+=S.cost(j.d)
            active+=j.d if b else -j.d
            if point>(N.seam,0) and not last[h]:
                last[h]=active+j.d
            check(0<=active<=C,"prefix")
        values[h]=saved
        check(not active and last[h]<=C-early,"release")
    check(last[1]==C-early and last[-1]<=C-2*S.L,"slack")
    check(values[1]-values[-1]==delta,"upper/fallback")
    # Only the second column of the first pair gains any extra supply.
    anchors=[j for j in N.jobs if j.test==-1]
    after=sum(j.d for j in anchors if j.column>2 and j.start[0]==N.seam)
    check(after==C-3*S.L,"outside supply")
    check(sum(j.d for j in anchors)==C+S.L,"one new band")
    check(len(N.jobs)==pre+len(N.body.jobs)+S.h,"job count")
    for j in N.jobs:
        check(0<=j.start[0]<j.end[0]<=N.T and j.d in (S.a,S.b),"physical")
        bonus=N.bonus(j)
        if j.test!=-3:check(not bonus,"mispriced")
        check(bonus>=0,"negative residual")
    check(values[1]+N.body.target==N.target,"independent target")
    stats['pre_jobs']+=pre
    stats['jobs']+=len(N.jobs)
    stats['gap_gt_gcd']+=int(delta>gcd(S.ca,S.cb))
    stats['last_one']+=int(last[-1]==C-2*S.L)


def audit(v,triples,X,s,stats):
    N=construct(v,triples,s)
    inspect(N,stats)
    x0=None
    for b in (False,True):
        raw=N.raw(b)
        endpoints(raw)
        cert=N.lp(b)
        report=lp_check(raw,*cert)
        check(report["value"]==N.target and report["partial"]>0,"fractional")
        check(x0 is None or x0==cert[0],"not simultaneous")
        x0=cert[0]
        stats['partial']+=report['partial']
        stats["vertices"]+=1
        for x in [None]+sorted(X):
            c,d,e=N.schedule(x)
            check(e==(coins(s) if x is None else 0),"gap")
            run(raw,c,d,e,stats)
    stats["strips"]+=1
    stats["NO"]+=not X


def test(full):
    stats=Counter()
    specs=[Spec(),Spec(1,2,1,2),Spec(1,2,3,2),Spec(2,3,4,9),Spec(2,3,2,3)]
    if full:
        specs.extend([Spec(1,2,5,3),Spec(2,3,4,5),Spec(3,5,2,1),Spec(4,6,4,5),
                      Spec(6,10,3,5),Spec(4,5,3,1),Spec(3,7,9,14),Spec(3,4,6,8),
                      Spec(2,3,2,1),Spec(3,5,3,5)])
    for v,t in [(0,()),(1,((1,-1,1),)),(1,((1,1,1),(-1,-1,-1)))]:
        X=signed(v,t,stats)
        for s in specs:
            audit(v,t,X,s,stats)
    if full:
        for p,q in product(product((1,-1),repeat=3),repeat=2):
            signed(1,(p,q),stats)
        for i in range(3):
            t=[(1,-1,2),(-1,-1,2),(1,1,-2)][:1+i]
            X=signed(2,t,stats)
            audit(2,t,X,specs[i],stats)
        # Test the arithmetic over the full box, avoiding physical expansions.
        for a,b,A,B in product(range(1,6),range(2,9),range(1,8),range(1,7)):
            if a<b:
                s=Spec(a,b,A,B)
                check(coins(s)==design(s).P.delta,"synthesis")
                stats["arith"]+=1
    return dict(result="PASS",stats=stats)


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--full",action="store_true")
    print(json.dumps(test(p.parse_args().full),indent=2,sort_keys=True))
