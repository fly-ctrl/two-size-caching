"""Fixed capacity, permanent aligned addresses, forced services.

The exact solver enumerates all addresses of every object. It sees only
sizes, requests and capacity. Counts below each feasible pair follow by
voluntary evictions, including the last one before a proposed hit.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations,product
import json
from random import Random

from slots import check,layout,realize


def bundle(a,b,A,B,C,n,t,edges):
    r=C//a
    check(0<a<b<=C and r>=2 and min(A,B,n)>0)
    m=n*r+2*len(edges)
    center=layout(r,n,edges)
    band=tuple(range(m,2*m))
    sizes=(a,)*m+(b,)*m
    word=band+center+band
    check(Counter(word)==Counter(list(range(2*m))*2) and len(word)==4*m)
    check(all(i!=j for i,j in zip(word,word[1:])))
    check(all(sizes[i]==a for i in word[m:3*m]))
    return C,max(0,2*m*(A+B)-A*((r-1)*n+t)),sizes,word


def blocks(C,sizes):
    return [tuple(((1<<d)-1)<<i for i in range(0,C-d+1,d)) for d in sizes]


def trial(word,position,desired=None):
    """Overwrite intersected cells, evicting each intersected object as a whole."""
    live={}
    hits=set()
    for j in word:
        if j in live:
            hits.add(j)
        X=position[j]
        for i in tuple(live):
            if live[i]&X:
                del live[i]
        if desired is None or j in desired:
            live[j]=X
    return hits


def subsets(n):
    for k in range(n+1):
        for s in combinations(range(n),k):
            yield frozenset(s)


def best(n,E):
    return max((S for S in subsets(n) if all(i not in S or j not in S for i,j in E)),
               key=len)


def frontier(r,h,a,b,n,ind):
    return [(r-1)*n+ind]+[n*(r-1-min((k*b+a-1)//a,r-(h-k)*b//a)) for k in range(1,h)]


def raw(C,sizes,word,stats):
    """No permutation symmetry reductions. A larger retained set can be thinned."""
    menu=blocks(C,sizes)
    m=len(sizes)//2
    between=[set() for _ in sizes]
    pos={}
    for t,j in enumerate(word):
        if j in pos:
            between[j]=tuple(set(word[pos[j]+1:t]))
        else:
            pos[j]=t
    best={}
    for step,p in enumerate(product(*menu)):
        scores=[0,0]
        for j,v in enumerate(between):
            msk=p[j]
            for i in v:
                if p[i]&msk:
                    break
            else:
                scores[int(j>=m)]+=1
        x,y=scores
        if x>best.get(y,-1) or step%157==0:
            held=trial(word,p)
            check(sum(i<m for i in held)==x and x+y==len(held))
            stats["chronological_rechecks"]+=1
        best[y]=max(best.get(y,-1),x)
    stats["placements"]+=step+1
    return [max(x for j,x in best.items() if j>=i) for i in range(max(best)+1)]


def compare(a,b,C,n,E,stats,cut):
    r,h=C//a,C//b
    S=best(n,E)
    A,B=5,7
    _,budget,d,w=bundle(a,b,A,B,C,n,len(S),E)
    m=len(d)//2
    upper=frontier(r,h,a,b,n,len(S))
    check(min(upper)>=0 and budget==2*m*(A+B)-A*upper[0])
    stats["instances"]+=1
    stats["pairs"]+=sum(v+1 for v in upper)
    if (r*h)**m<=cut:
        z=raw(C,d,w,stats)
        check(z==upper,a,b,C,n,E,z,upper)
        stats["exhaustive"]+=1
    menu=blocks(C,d)
    for k,value in enumerate(upper):
        if k==0:
            placement=realize(r,n,E,S)+(0,)*m
            wanted={i*r+j for i in range(n) for j in range(r) if i in S or j>0}
        else:
            T=max((tuple(range(k)),tuple(range(h-k,h))),key=lambda T:
                sum(all(not (p&menu[m][q]) for q in T) for p in menu[0]))
            free=[j for j,p in enumerate(menu[0]) if all(not (p&menu[m][q]) for q in T)]
            skip=next(u for u in range(h) if u not in T)
            front=tuple(free[min(i%r,len(free)-1)] if i<n*r else free[-1] for i in range(m))
            placement=front+T+(skip,)*(m-k)
            wanted={i*r+j for i in range(n) for j in range(len(free)-1)}|set(range(m,m+k))
        p=[choices[j] for choices,j in zip(menu,placement,strict=True)]
        check(len(wanted)==value+k and sum(j>=m for j in wanted)==k)
        check(trial(w,p,wanted)==wanted,a,b,C,n,E,k)
        stats["witnesses"]+=1
    for A,B in [(1,1),(a,b),(9,1),(1,37),(2,2001)]:
        scores=[A*v+B*k for k,v in enumerate(upper)]
        if len(S)*A>C*B:
            check(all(y<scores[0] for y in scores[1:]))
        stats["fee_pairs"]+=1


def arithmetic(full,stats):
    for a in range(1,22 if full else 8):
        for b in range(a+1,(30 if full else 12)):
            for C in range(max(2*a,b),min((12 if full else 7)*b,6*b+2*a)):
                r,h=C//a,C//b
                if h<2:
                    continue
                x,y=blocks(C,(a,b))
                expected=frontier(r,h,a,b,1,0)
                for k in range(1,h):
                    rows=[]
                    for T in combinations(y,k):
                        mask=sum(T)
                        rows.append(sum(not (i&mask) for i in x))
                    check(max(rows)==expected[k]+1,a,b,C,k,rows,expected)
                    stats["slot_subsets"]+=len(rows)
                    stats["slot_minima"]+=1
                    stats["tail_savings"]+=expected[k]>r-1-(k*b+a-1)//a
                    stats["head_savings"]+=expected[k]>r-1-(r-(h-k)*b//a)


def tiny(full,stats):
    for a,b,C in ((2,3,3),(3,4,4),(3,5,5),(4,5,7),(8,9,14)):
        for n in range(1,5 if full else 3):
            size=tuple((a,b)[j%2] for j in range(n))
            placements=list(product(*blocks(C,size)))
            for w in product(range(n),repeat=(6 if full else 4)):
                expected=sum((1 if size[j]==a else 7) for i,j in enumerate(w) if not i or w[i-1]!=j)
                for p in placements:
                    last=-1
                    paid=0
                    for j in w:
                        if j!=last:
                            if last>=0:check(p[last]&p[j])
                            paid+=1 if size[j]==a else 7
                        last=j
                    check(paid==expected)
                stats["low_capacity"]+=1


def test(full):
    r=Random(42083)
    count=Counter()
    arithmetic(full,count)
    tiny(full,count)
    for a,b,C in ((1,2,2),(2,3,5),(4,5,10),(2,3,7),(3,4,9),(2,3,9),(3,5,10),(3,5,14)):
        for n in range(1,5 if full else 3):
            E=list(combinations(range(n),2))
            for mask in range(2**len(E)):
                edges=[e for i,e in enumerate(E) if mask>>i&1]
                compare(a,b,C,n,edges,count,180000 if full else 2000)
    for _ in range(2300 if full else 60):
        a=r.randrange(1,10)
        b=r.randrange(a+1,2*a+3)
        C=r.randrange(max(b,2*a),b*7+1)
        n=r.randrange(1,8)
        edges=[e for e in combinations(range(n),2) if r.randrange(3)==1]
        compare(a,b,C,n,edges,count,0)
    return dict(count,result="PASS")


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("--full",action="store_true")
    print(json.dumps(test(ap.parse_args().full),sort_keys=True,indent=2))
