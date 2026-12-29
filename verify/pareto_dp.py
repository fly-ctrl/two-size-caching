"""Two-dimensional exact interval sweep from endpoints and dual rows.

A state consists of remaining loads grouped by closing coordinate, plus
the two incurred losses. A packed integer holds the remaining load at
every future cut ignoring new opens. For pruning, states with the same
two losses and the same loads at all priced rows can simulate states with
uniformly larger intermediate loads. All decisions here are integral.
No column, anchor, clause, fractionality or formula information is used.
"""
from collections import Counter, defaultdict


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def minimal(pairs):
    result=[]
    for x,y in sorted(set(pairs)):
        if not result or result[-1][1]>y:
            result.append((x,y))
    return tuple(result)


def bounds(jobs, C, rows, high):
    """Dual certificate. Each unit is counted once in objective one,
    and exactly once for the size 'high' in objective two.
    Any missing coefficients are filled with nonnegative upper boxes.
    Rows apply after the last coordinate of each date.
    """
    dates=sorted({i[0] for t,u,d in jobs for i in (t,u)})
    require(C>0 and high>0 and dates and set(rows).issubset(dates),"dates")
    last=dates[-1]
    x=y=0
    sums={}
    for t in dates:
        sums[t]=x,y
        p,q=rows.get(t,(0,0))
        require(min(p,q)>=0 and (t!=last or p+q==0),"row price")
        x+=p
        y+=q
    boxes=[]
    T,U=C*x,C*y
    for a,b,d in jobs:
        require(a[0]<b[0] and d>0,"interval")
        p,q=sums[a[0]]
        x,y=sums[b[0]]
        i=1+p-x
        j=int(d==high)+q-y
        require(min(i,j)>=0,"excess job coefficient")
        boxes.append((i,j))
        T+=d*i
        U+=d*j
    return T,U,boxes


def sweep(jobs, C, rows, high, budget, stats, *, prune=True):
    T,U,boxes=bounds(jobs,C,rows,high)
    A,B=budget
    require(A>=0 and B>=0,"negative budget")
    pts=sorted({i for a,b,d in jobs for i in (a,b)})
    last={t[0]:i for i,t in enumerate(pts)}
    at={v:i for i,v in enumerate(pts)}
    offers=defaultdict(Counter)
    future=Counter()
    width=0
    for (a,b,d),(p,q) in zip(jobs,boxes,strict=True):
        i=at[a]
        dist=at[b]-i
        width=max(width,dist)
        offers[i][dist,d,p,q]+=1
        future[a[0]]+=d
    # Lane j is the volume left after j more releases (and no more
    # starts). A guard bit per lane permits parallel comparisons.
    w=C.bit_length()+1
    mask=(1<<w)-1
    stripes=[((1<<(w*i))-1)//mask for i in range(width+1)]
    flags=stripes[-1]<<(w-1)
    dates=sorted({last[t] for t,(p,q) in rows.items() if p or q})
    states={(0,0,0)}
    for i,(t,col) in enumerate(pts):
        p,q=rows.get(t,(0,0))
        j=last[t]
        right=(j-i)*w
        release=1
        observed=sum(mask<<((k-i)*w) for k in dates if i<=k<i+width)
        groups=list(offers[i].items()) or [((0,1,0,0),0)]
        for group,((dist,d,px,py),n) in enumerate(groups):
            future[t]-=n*d
            token=d*stripes[dist]
            if prune:
                lanes=defaultdict(list)
            new=set()
            for x,y,packed in states:
                v=packed>>(w*release)
                free=C-(v&mask)
                need=C-((v>>right)&mask)-future[t]
                lo=0
                hi=min(n,free//d)
                # Even taking all unopened jobs on this date must suffice.
                if p:lo=max(lo,-(((A-x)//p-need)//d))
                if q:lo=max(lo,-(((B-y)//q-need)//d))
                if px:lo=max(lo,n-(A-x)//(d*px))
                if py:lo=max(lo,n-(B-y)//(d*py))
                for k in range(lo,hi+1):
                    a=x+(n-k)*d*px
                    b=y+(n-k)*d*py
                    z=v+k*token
                    if i==j and group+1==len(groups):
                        deficit=C-(z&mask)
                        a+=p*deficit
                        b+=q*deficit
                    if a>A or b>B:continue
                    if not prune:
                        new.add((a,b,z))
                        continue
                    row=lanes[a,b,z&observed]
                    # A smaller load in every lane is at least as good.
                    guard=z|flags
                    if any(((guard-u)&flags)==flags for u in row):
                        stats["dominated"]+=1
                        continue
                    row[:]=[u for u in row if (((u|flags)-z)&flags)!=flags]
                    row.append(z)
            if prune:
                new={(a,b,z) for (a,b,_),row in lanes.items() for z in row}
            states=new
            stats["states"]+=len(states)
            stats["peak"]=max(stats["peak"],len(states))
            release=0
            if not states:return T,U,()
        if i==j:
            require(not future[t],"unaccounted starts")
            stats["dates"]+=1
    require(all(v==0 for x,y,v in states),"unreleased")
    return T,U,minimal((x,y) for x,y,v in states)
