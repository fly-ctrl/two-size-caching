"""Adversarial one-row tests, generated independently of the formula code.

The dynamic program permits all underfull cuts that could still beat a
specified loss, including several changes with the same leading date.
"""
from collections import Counter,defaultdict
from math import lcm
from certify import check


def fixture(a,b,p,q,length,x,y,*,reverse=False,copies=1,H=None):
    L=lcm(a,b)
    H=H or q*(L+12)
    X,Y=p*H+1,q*H
    M=4*p+3
    jobs=[]
    prof=[L]+[(1+int(slot!=j))*L for slot in (x,y) for j in range(length)]
    def give(t,i,j,d,n):
        fee=X if d==a else Y
        jobs.extend([((t,i),(t+fee,j),d,fee*d)]*n)
    def layer(t,d,anchor=False):
        for i,u in enumerate(prof):give(t,i,i,d,(u if anchor else 2*L)//d)
        return t+(X if d==a else Y)
    def filter_bands(t):
        for _ in range(L//b):t=layer(layer(t,a),b)
        return t
    t=layer(0,b,True)
    for k in range(copies):
        if copies>1:t=filter_bands(t)
        launch=t+M*Y+X
        end=2*launch-t+2*X
        # Print no duplicate duration sequences from the full generator.
        for i,u in enumerate(prof):
            starts=[t+M*Y+z*X for z in range(4)] if i==0 else (
                [t+M*Y,end-3*X,end-2*X,end-X] if i<=length else
                [t,t+X,launch+X,launch+2*X])
            j=t
            while j<end:
                if j in starts:
                    give(j,i,i,a,L//a-1 if not i else 2*L//a)
                    j+=X
                else:
                    give(j,i,i,b,2*L//b)
                    j+=Y
            check(j==end,"tile")
        for i in range(length):
            target=length-1-i if reverse else i
            give(launch,i+1,1+length+target,a,1)
        give(launch+2*X,len(prof),0,a,1)
        t=layer(end,b)
        if copies>1:t=filter_bands(t)
    return jobs,layer(t,b,True),sum(prof)


def solve(data,budget,stats):
    """Minimum area lost, or None if all losses exceed budget."""
    jobs,tend,C=data
    offers=defaultdict(Counter)
    times=defaultdict(set)
    for (t,i),(u,j),d,w in jobs:
        check(w==(u-t)*d and min(d,w)>0,"unit price")
        offers[t,i][(u,j),d]+=1
        times[t].add(i)
        times[u].add(j)
    cur={():0}
    dates=sorted(times)
    for t,end in zip(dates,dates[1:]+[tend+1]):
        check(t<end,"dates")
        rem=sum(q*d for i in times[t] for (r,d),q in offers[t,i].items())
        nxtmax=C if t<tend else 0
        for i in sorted(times[t]):
            cut=(t,i)
            jobs=offers[cut]
            for (r,d),n in list(jobs.items()) or [(((0,0),1),0)]:
                rem-=n*d
                new={}
                for state,cost in cur.items():
                    line=tuple((j,x) for j,x in state if j!=cut)
                    now=sum(x for j,x in line)
                    moves=sum(x for j,x in line if j[0]>t)
                    lo=nxtmax-moves-rem-(budget-cost)//(end-t)
                    hi=min(n,(C-now)//d)
                    for k in range(max(0,-((-lo)//d)),hi+1):
                        val=line
                        if k:
                            kv=dict(val)
                            kv[r]=kv.get(r,0)+d*k
                            val=tuple(sorted(kv.items()))
                        if new.get(val,budget+1)>cost:new[val]=cost
                cur=new
                stats["transitions"]+=len(cur)
                stats["peak"]=max(stats["peak"],len(cur))
                if not cur:return None
        check(rem==0,"remaining")
        cur={state:cost+(end-t)*(nxtmax-sum(x for j,x in state)) for state,cost in cur.items()}
        check(all(0<=v<=budget for v in cur.values()),"bounds")
    return cur.get(())
