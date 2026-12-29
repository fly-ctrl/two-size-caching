"""Find the entire nondominated set by sweeping raw interval choices."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from random import Random
import json

from pareto_dp import bounds, minimal, sweep
from rays import Formula, Spec, construction, assemble, prefix, Pre, Front, Rays, Canonical
from certify import check


def brute(jobs,C,rows,high,budget):
    t,u,_=bounds(jobs,C,rows,high)
    cuts={i for a,b,d in jobs for i in (a,b)}
    scores=[]
    for mask in product((0,1),repeat=len(jobs)):
        take=[j for j,b in zip(jobs,mask) if b]
        if any(sum(d for a,b,d in take if a<=cut<b)>C for cut in cuts):
            continue
        x=t-sum(d for a,b,d in take)
        y=u-sum(d for a,b,d in take if d==high)
        if x<=budget[0] and y<=budget[1]:scores.append((x,y))
    return t,u,minimal(scores)


def controls(rng,z,n):
    for _ in range(n):
        C=rng.randrange(1,21)
        jobs=[]
        high=3
        # Dates before, across and beyond one distinguished cut.
        for i in range(rng.randrange(1,12)):
            a=rng.randrange(5)
            b=rng.randrange(a+1,6)
            d=rng.choice([1,2,3,4,5])
            jobs.append(((a,rng.randrange(3)),(b,rng.randrange(3)),d))
        t=rng.choice(sorted({a[0] for a,b,d in jobs}))
        premium=int(rng.randrange(2) and all(d==high for a,b,d in jobs if a[0]<=t<b[0]))
        prices={t:(rng.randrange(2),premium)}
        limit=rng.choice([(1000,1000),(rng.randrange(30),rng.randrange(30))])
        ref=brute(jobs,C,prices,high,limit)
        for prune in [True,False]:
            got=sweep(jobs,C,prices,high,limit,z,prune=prune)
            check(got==ref,("random",jobs,C,prices,limit,ref,got))
        z["subsets"]+=2**len(jobs)
        z["controls"]+=1


def compact(s,truth):
    # A 2-name homogeneous test, including a forced choice when false.
    # A false first name is compatible with the positive clause iff truth.
    F=Formula(2,((0,1,1),)*s.h,((0,0,int(truth)),)*s.h)
    items,plans=prefix(s,F.bands)
    keep,home=plans[0]
    raw=assemble(0,(),s,Pre(Front(0),0,0,0,0),F,items,{1:keep},{1:home},1)
    return Rays(Canonical(**vars(raw)),plans)


def solve(data,truth,z):
    s,N=data.s,data.base
    h,m=s.a,s.b
    high=h if s.x>s.y else m
    H=h*m
    jobs=[(j.start,j.end,j.d) for j in N.jobs]
    # Verify that compact endpoint grouping is precisely an ends-first
    # expansion to this word. This is for the aggregate path.
    raw=N.raw()
    seen=set()
    order=[]
    for i in raw.word:
        a,b,d=jobs[i]
        check(raw.size[i]==d,"size")
        order.append((b,0) if i in seen else (a,1))
        seen.add(i)
    check(order==sorted(order) and Counter(raw.word)=={i:2 for i in range(len(jobs))},
          "ends-first expansion")
    dates=sorted({v[0] for a,b,d in jobs for v in (a,b)})
    rows={0:(1,0)}
    check(dates[:2]==[0,1],"front date")
    for a,b in zip(dates[1:],dates[2:]):
        rows[a]={H:(0,1),5*H:(1,0),6*H:(1,1)}[b-a]
    result=sweep(jobs,N.capacity,rows,high,(m,H),z)
    u,v=data.counts
    e,j,vec=result
    check(e==h*u+m*v and j==(h*u if high==h else m*v),"upper totals")
    if truth:
        wanted=[(0,0)]
    elif high==h:
        wanted=[(m,0),(h,h),(0,H)]
        if m<2*h:wanted.append((m-h,H-h))
    else:
        wanted=[(h,0),(0,H)]
    check(vec==tuple(sorted(wanted)),(s,truth,result,wanted))
    z["jobs"]+=len(jobs)
    z["negative"]+=int(not truth)
    z["corners"]+=len(vec)
    z["circuits"]+=1
    return [(x,y//high) for x,y in vec]


def run(full,large=False):
    out=Counter()
    controls(Random(249235),out,500 if full else 80)
    z=Counter()
    cases=[]
    sizes=[(1,2),(2,3)]
    if full:sizes.extend([(1,4),(2,5),(3,4),(3,5),(4,7)])
    for h,m in sizes:
        for positive in [True,False]:
            s=Spec(h,m,h*(5+positive),m*(6-positive))
            for truth in [False,True]:
                vec=solve(compact(s,truth),truth,z)
                cases.append([h,m,positive,truth,vec])
    actual=Counter()
    signed=[]
    for h,m in ([(1,2),(2,3),(3,5)] if large else [(1,2),(2,3)] if full else []):
        for pos in (True,False):
            s=Spec(h,m,h*(5+pos),m*(6-pos))
            for truth in ([True,False] if h==1 else [False]):
                F=((1,1,1),(-1,-1,(1 if truth else -1)))
                vec=solve(construction(1,F,s),truth,actual)
                signed.append([h,m,pos,truth,vec])
    return dict(result="PASS",small=out,repeated=z,frontiers=cases,
                actual=actual,signed=signed)


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--full",action="store_true")
    p.add_argument("--large",action="store_true",help="also sweep signed sizes 3,5")
    args=p.parse_args()
    print(json.dumps(run(args.full or args.large,args.large),sort_keys=True,indent=2))
