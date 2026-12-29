"""Independent transfer over whole jobs. Only uses priced endpoint data.

At a coordinate, all closing jobs have left. Pending demand is aggregated
by the exact closing coordinate. Equal (end, size) jobs starting now are
exchangeable. We forget nothing needed to extend a state. Checkpoint
equality follows from the supplied price identities alone.
"""
from collections import defaultdict, Counter
from itertools import groupby
from certify import check


def decision(jobs, price, scale, end, C, goal, stats):
    check(end*C==scale*goal and C>0 and scale>0, "calendar dual")
    offer=defaultdict(Counter)
    points=set()
    for (l,r,d),p in zip(jobs,price,strict=True):
        check(0<=l[0]<r[0]<=end and (r[0]-l[0])*d==scale*p and p>0 and d>0, "price")
        points.add(l)
        points.add(r)
        offer[l][r,d]+=1
    states={()}
    for day,it in groupby(sorted(points),key=lambda t:t[0]):
        rows=list(it)
        closings={q for q in points if q[0]==day}
        ending={r for state in states for r,a in state if r in closings}
        future=sum(d*n for q in rows for (r,d),n in offer[q].items())
        target=C if day<end else 0
        for q in rows:
            if q in ending:
                states={tuple((r,d) for r,d in state if r!=q) for state in states}
            for (r,d),n in offer[q].items():
                future-=d*n
                nex=set()
                for row in states:
                    live=sum(c for t,c in row)
                    out=sum(c for t,c in row if t[0]==day)
                    low=max(0,-((live-out+future-target)//d))
                    high=min(n,(C-live)//d,(target-live+out)//d)
                    for k in range(low,high+1):
                        if not k:
                            nex.add(row)
                        else:
                            a=dict(row)
                            a[r]=a.get(r,0)+k*d
                            nex.add(tuple(sorted(a.items())))
                states=nex
                stats['peak']=max(stats['peak'],len(states))
                stats['states']+=len(states)
                if not states:
                    return False
        check(not future,"account")
        states={state for state in states if sum(c for t,c in state)==target}
        if not states:return False
    return states=={()}
