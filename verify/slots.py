"""Fixed cache lines with mandatory loads. All labels are zero based.
No solver is needed. Words are in chronological order here.
"""
from collections import defaultdict
from itertools import groupby,product,combinations


def check(ok,*args):
    if not ok:
        raise AssertionError(args)


def panels(c,n,origins,ends):
    """C-way crossing intervals with two service points between visits."""
    holes=defaultdict(list)
    for i,(src,dst) in enumerate(zip(origins,ends,strict=True)):
        holes[src].append(c*n+i)
        holes[dst].append(c*n+i)
    out=[]
    for i in range(n):
        local=list(range(c*i,c*(i+1)))
        out+=local[:-1]+sorted(holes[i,0])+local[-1:]
        out+=sorted(holes[i,1])+local[:1]+sorted(holes[i,2])+local[1:]
    return tuple(out)


def layout(c,n,edges):
    origins=[(a,0) for a,b in edges for _ in range(2)]
    ends=[(b,h) for a,b in edges for h in (0,2)]
    return panels(c,n,origins,ends)


def realize(c,n,edges,S):
    """Permanent addresses for the independent set S (more hits are harmless)."""
    addr=[]
    for i in range(n):
        p=list(range(c))
        if i not in S:
            p[0],p[-1]=p[-1],p[0]
        addr+=p
    for a,b in edges:
        addr.extend((c-1,0 if b in S else c-1))
    return tuple(addr)


def rigid(c,n,edges):
    origins=[(v,0) for e in edges for v in e]
    ends=[(n+2+i,h) for i in range(len(edges)) for h in (0,2)]
    return panels(c,n+2+len(edges),origins,ends)


def selector(n,gates):
    """Triples pass if two consecutive literals have the same truth value.
    Each integer t represents variable t//2, negated iff t is odd.
    """
    origins=[(t//2,(t%2)*2) for g in gates for t in g]
    ends=[(n+2+i,h) for i in range(len(gates)) for h in (0,1,2)]
    return panels(2,n+2+len(gates),origins,ends)


def split(n,clauses):
    aux=[2*(n+i) for i in range(len(clauses))]
    ref=2*(n+len(clauses))
    return (n+len(clauses)+1,
            [(p,q^1,u) for (p,q,r),u in zip(clauses,aux,strict=True)]+
            [(u^1,r^1,ref) for (p,q,r),u in zip(clauses,aux,strict=True)])


def covers(n,edges):
    """Adjacent-equality version of a vertex cover counting instance."""
    o=2*n
    pins=[(x,o,x^1) for x in range(0,o,2)]
    tri=[]
    for i,j in edges:
        t=(2*i,2*j,o)
        for a,b,c in [t,t[1:]+t[:1],t[2:]+t[:2]]:
            tri.append((a,b^1,c))
    return n+1,pins+tri


def fault_count(c,w,place):
    cache=[None]*c
    miss=0
    for x in w:
        b=place[x]
        miss+=cache[b]!=x
        cache[b]=x
    return miss


def direct(c,w,place):
    """Return hit identities for a double-occurrence word."""
    cache=[None]*c
    hits=set()
    for x in w:
        b=place[x]
        check(0<=b<c)
        if cache[b]==x:
            hits.add(x)
        cache[b]=x
    return hits


def peel(w):
    """Partition disjoint charged pairs and extract the residual multigraph."""
    z=[x for x,_ in groupby(w)]
    b=0
    edges=[]
    while len(z)>=3:
        x=z.pop()
        if x==z[-2]:
            edges.append((x,z[-1]))
        else:
            z.pop()
            b+=1
    return b+len(z),edges


def burst(edges,r):
    # Read the Lean list as a reverse-time stack.
    return tuple(t for x,y in reversed(edges) for t in (y,x)*(r+1))


def conflicts(w):
    """List of all identities between the owner's first and second requests."""
    live={}
    seen={}
    for x in w:
        if x in live:
            seen[x]=live.pop(x)
        else:
            check(x not in seen)
            live[x]=set()
        for i in live:
            if i!=x:
                live[i].add(x)
    check(not live and set(seen)==set(range(len(seen))))
    return tuple(seen[i] for i in range(len(seen)))


def color(c,adj):
    """Contract vertices sharing a (c-1)-clique in their neighborhoods."""
    if c<2 or c>5:
        return raw_color(c,adj)
    here=list(range(len(adj)))
    g=adj
    while True:
        labels=list(range(len(g)))
        def root(x):
            while labels[x]!=x:
                labels[x]=labels[labels[x]]
                x=labels[x]
            return x
        common={}
        for i,N in enumerate(g):
            # Skipping a large neighborhood just leaves more search.
            if len(N)>12:
                continue
            for A in combinations(sorted(N),c-1):
                if all(x in g[y] for x,y in combinations(A,2)):
                    j=common.setdefault(A,i)
                    labels[root(i)]=root(j)
        codes={v:i for i,v in enumerate(sorted(set(map(root,range(len(g))))))}
        if len(codes)==len(g):
            break
        f=[codes[root(i)] for i in range(len(g))]
        Q=[set() for _ in codes]
        for i,E in enumerate(g):
            Q[f[i]].update(f[j] for j in E)
            if f[i] in Q[f[i]]:
                return None
        here=[f[i] for i in here]
        g=Q
    b=raw_color(c,g)
    if b is None:
        return None
    a=tuple(b[i] for i in here)
    check(all(a[i]!=a[j] for i,E in enumerate(adj) for j in E))
    return a


def raw_color(c,adj):
    """Exact graph coloring with symmetry breaking. Entries in adj are sets."""
    a=[None]*len(adj)
    left={i for i,N in enumerate(adj) if N}
    def visit(k):
        if not left:
            return True
        x=max(left,key=lambda i:(len({a[j] for j in adj[i] if a[j] is not None}),len(adj[i]),i))
        bad={a[j] for j in adj[x]}
        left.remove(x)
        for v in range(min(c,k+1)):
            if v not in bad:
                a[x]=v
                if visit(max(k,v+1)):
                    return True
        a[x]=None
        left.add(x)
        return False
    return tuple(v or 0 for v in a) if visit(0) else None


def prescribe(c,between,hits):
    """Obtain a placement respecting a prescribed set of hits, or None."""
    N=[set() for _ in between]
    for i in hits:
        for j in between[i]:
            N[i].add(j)
            N[j].add(i)
    if c!=2:
        return color(c,N)
    a=[None]*len(N)
    for root in range(len(N)):
        if a[root] is not None:
            continue
        a[root]=0
        Q=[root]
        while Q:
            t=Q.pop()
            for v in N[t]:
                if a[v] is None:
                    a[v]=1-a[t]
                    Q.append(v)
                elif a[v]==a[t]:
                    return None
    return tuple(a)


def winners(n,gates,exhaustive=False):
    w=selector(n,gates)
    jobs=conflicts(w)
    base=2*(n+2)
    def tree(z,want):
        assignment=prescribe(2,jobs,want)
        if assignment is None:
            return
        if len(z)==len(gates):
            check(direct(2,w,assignment)==want,"extra hit")
            yield z
            return
        for b in range(2):
            yield from tree(z+(b,),want|{base+2*len(z)+b})
    if exhaustive:
        for z in product(range(2),repeat=len(gates)):
            want=set(range(base))|{base+2*i+x for i,x in enumerate(z)}
            if prescribe(2,jobs,want) is not None:
                yield z
    else:
        yield from tree((),set(range(base)))


def fifo(c,w):
    """Exact dynamic program when first and last visits have the same order."""
    start=list(dict.fromkeys(w))
    end=list(dict.fromkeys(reversed(w)))[::-1]
    check(start==end and len(w)==2*len(start) and all(w.count(x)==2 for x in start))
    # Per line: most recent open identity or None, with its survival bit.
    Q={((None,False),)*c:0}
    seen=set()
    for x in w:
        D={}
        for s,v in Q.items():
            if x not in seen:
                for i,(y,_) in enumerate(s):
                    t=s[:i]+((x,y is None),)+s[i+1:]
                    D[t]=max(D.get(t,-1),v)
            else:
                # If x is no longer last on its line, it cannot score.
                for i,(y,ok) in enumerate(s):
                    if y==x:
                        t=s[:i]+((None,False),)+s[i+1:]
                        D[t]=max(D.get(t,-1),v+int(ok))
                        break
                else:
                    D[s]=max(D.get(s,-1),v)
        seen.add(x)
        Q=D
    return max(Q.values(),default=0)


def dates(w):
    m=len(w)//2
    t=[[] for _ in range(m)]
    for k,x in enumerate(w):
        t[x].append(k)
    check(all(len(X)==2 for X in t))
    return tuple(map(tuple,t))


def budget(c,dates,H):
    """At any excess-depth point, at most c-1 chosen jobs."""
    for t in range(2*len(dates)):
        here={i for i,(x,y) in enumerate(dates) if x<=t<=y}
        if len(here&H)>c-int(len(here)>c):
            return False
    return True


def stack(c,dates,H):
    """Greedy using the most recent last release among all free addresses."""
    a=[None]*len(dates)
    end=[-1]*c
    for i in sorted(H,key=lambda i:dates[i][0]):
        x,y=dates[i]
        v=max((b for b in range(c) if end[b]<x),key=end.__getitem__,default=None)
        if v is None:
            return None
        a[i]=v
        end[v]=y
    for i,(x,y) in enumerate(dates):
        if i in H:
            continue
        free=set(range(c))-{a[j] for j in H if dates[j][0]<=y and x<=dates[j][1]}
        if not free:
            return None
        a[i]=min(free)
    return tuple(a)
