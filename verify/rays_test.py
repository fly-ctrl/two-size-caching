"""Repriced words, defect bounds, repeated clauses and exact underfull DP."""
from argparse import ArgumentParser
from collections import Counter
from dataclasses import replace
from itertools import product
from math import gcd
import json

from capsule import Formula, build, Spec, check
from capsule_test import run
from certify import lp_check
from packet_unit import solve
from rays import construction, code, delta


def arithmetic(full,out):
    n = 18 if full else 7
    for m in range(2,n+1):
        for h in range(1,m):
            if gcd(m,h)!=1:continue
            for A,B in product(range(1,n+1),repeat=2):
                s=Spec(h,m,A,B)
                gap=delta(s)*h*m
                x,y=s.x,s.y
                r,t=(h,m) if x>y else (m,h)
                out["tables"]+=1
                for i in range(t+2 if x!=y else 1):
                    M=r*i
                    for E in range(m+2):
                        if x!=y and (M-E)%t:continue
                        price=E*min(x,y)+abs(x-y)*M
                        out["pairs"]+=1
                        if price>=gap:continue
                        out["below"]+=1
                        out["exceptional"]+=int(E+M>0)
                        check(E<h and M+E+h<h*m and (E or not M), "narrow window")
                        if x!=y:check(i+E<t,"triangle")


def layer_decisions(full,out):
    # A real one-variable contradiction with no front layer. The DP uses
    # only starts, ends, size and cost, and permits any lost volume at any cut.
    cases=[(1,2,1,1),(1,2,1,2),(1,2,2,5),(2,3,3,4),(2,3,4,5)]
    if full:
        cases.extend([(2,3,2,3),(2,3,7,13),(3,4,3,5),(3,4,5,6),
                      (3,5,5,7),(3,5,5,10),(4,5,5,8),(4,5,7,8)])
    for a,b,A,B in cases:
        s=Spec(a,b,A,B)
        clauses=((0,0,0),)*s.h
        for sat in (False,True):
            N=build(Formula(1,clauses,() if sat else clauses),s)
            data=([(j.start,j.end,j.d,(j.end[0]-j.start[0])*j.d) for j in N.jobs],
                  N.T,N.capacity)
            q=Counter()
            ans=solve(data,delta(s)*a*b-1,q)
            check((ans==0 if sat else ans is None), ("DP",s,ans))
            out["dp_checked"]+=1
            out["dp_no"]+=not sat
            out["dp_jobs"]+=len(N.jobs)
            out["dp_states"]+=q["transitions"]
            out["dp_peak"]=max(out["dp_peak"],q["peak"])


def policy(rays,stats,x=None):
    s,N=rays.s,rays.base
    u,v=rays.counts
    check(u*s.ca+v*s.cb==N.target,"pair of counts")
    primary=u*s.a+v*s.b
    plans=[(rays.abandon(s.a),u-1,v),(rays.abandon(s.b),u,v-1)]
    if code(s):
        plans.append((rays.shift(),u-code(s)*s.m,v+code(s)*s.h))
    if code(s)>0:
        plans.append((rays.shift(fourth=True),u-s.m+1,v+s.h-1))
        stats["fourth"]+=1
    check(min(z for (_,_,z),_,_ in plans)==delta(s),"attained loss")
    if x is not None:
        plans.append((rays.exact(x),u,v))
    raw=N.raw()
    fee=replace(raw,price=raw.size,budget=2*sum(raw.size)-primary)
    alt=(s.a,s.b+s.a) if code(s)>0 else (s.a+s.b,s.b)
    opp=tuple(alt[int(d==s.b)] for d in raw.size)
    other=replace(raw,price=opp,budget=2*sum(opp)-u*alt[0]-v*alt[1])
    primal=None
    for forced in (False,True):
        r=replace(raw,forced=forced)
        z=N.lp(forced)
        if primal is None:primal=z[0]
        check(z[0]==primal,"shared LP")
        lp_check(r,*z,dense=len(r.size)<5000)
        stats["LPs"]+=1
        for (hit,home,loss),a,b in plans:
            run(r,hit,home,loss,stats)
            small=sum(raw.size[k]==s.a for k in hit)
            check((small,len(hit)-small)==(a,b),"type counts")
        if code(s):
            (hit,home,_),a,b=plans[2]
            run(replace(fee,forced=forced),hit,home,0,stats)
            diff=alt[0]*(u-a)+alt[1]*(v-b)
            check(diff<0,"strict excess")
            run(replace(other,forced=forced),hit,home,diff,stats)
            stats["changes"]+=2
    stats["circuits"]+=1
    stats["jobs"]+=len(raw.size)
    return raw.word,raw.size,raw.capacity,primal,rays.counts,plans


def physical(full,stats):
    samples=[(1,2),(2,3)]+([(2,4),(3,4),(3,5),(4,6)] if full else [])
    good=((1,-1,1),)
    bad=((1,1,1),(-1,-1,-1))
    for a,b in samples:
        for phi,x in [(good,(1,)),(bad,None)]:
            if not full and x is None:continue
            for fixed in [[(1,1),(2*b,1)],[(a,b),(3*a,3*b)],[(1,3*b),(2*a,2*b+1)]]:
                first=None
                for A,B in fixed:
                    T=construction(1,phi,Spec(a,b,A,B))
                    trial=policy(T,stats,x)
                    k=trial[:-1]+(tuple((H,addr) for (H,addr,_),_,_ in trial[-1]),)
                    if first is not None:
                        check(k==first,"identical word, vertex and all physical plans")
                        stats["same_price_region"]+=1
                    else:
                        first=k
                del first,k,T,trial


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--full",action="store_true")
    args=p.parse_args()
    out=Counter()
    arithmetic(args.full,out)
    layer_decisions(args.full,out)
    physical(args.full,out)
    print(json.dumps(dict(out,result="PASS"),sort_keys=True,indent=2))


if __name__=="__main__":
    main()
