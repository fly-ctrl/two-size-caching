"""Exhaustive hit-set check via an independent SAT solver and positive LRAT hints.

The solver is optional. From a raw two-visit optional instance with
a tight dual price certificate, encode exact retained loads by unary
thresholds. Exclude each known solution and check unsatisfiability.
No block, test, graph, variable or cut dominance assumption in the CNF.
"""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from certify import check,endpoints


def validate(raw,u,scale,upper=None):
    w,d=raw.word,raw.size
    if upper is None:upper=[0]*len(d)
    check(len(upper)==len(d) and all(v>=0 for v in upper),"upper boxes")
    check(not raw.forced and len(u)==len(w) and scale>0 and min(u)>=0,"bad price data")
    l,r=endpoints(raw)
    p=[0]
    for x in u:p.append(p[-1]+x)
    check(raw.capacity*p[-1]+sum(x*y for x,y in zip(d,upper,strict=True))==scale*(raw.baseline-raw.budget),"dual value")
    for j,x in enumerate(d):
        check(x*(p[r[j]]-p[l[j]]+upper[j])==raw.price[j]*scale,"price of job")
    return l,r


def feasible(raw,S):
    left,_=endpoints(raw)
    s=set(S)
    check(len(s)==len(S) and all(0<=i<len(raw.size) for i in s),"indices")
    load=0
    for t,i in enumerate(raw.word):
        add=left[i]==t
        if raw.forced and add and load+raw.size[i]>raw.capacity:return False
        if i in s:load+=raw.size[i]*(1 if add else -1)
        if raw.forced and not add and load+raw.size[i]>raw.capacity:return False
        if load>raw.capacity or load<0:return False
    check(load==0,"final inventory")
    return sum(raw.price[i] for i in s)>=raw.baseline-raw.budget


def dimacs(raw,cert,exclude):
    u,scale,*box=cert
    left,_=validate(raw,u,scale,*box)
    n=len(raw.size)
    c=raw.capacity
    a=[(n+1,)]
    if box:
        a.extend((i+1,) for i,q in enumerate(box[0]) if q)
    # Signed variable representing whether the load after t is at least k.
    def bit(t,k):
        if k<=0:return n+1
        if t<0 or k>c:return -(n+1)
        return n+1+c*t+k
    def clause(*row):
        if n+1 not in row:
            a.append(tuple(x for x in row if x!=-(n+1)))
    for t,i in enumerate(raw.word):
        delta=raw.size[i]*(1 if left[i]==t else -1)
        for k in range(c+2):
            new=bit(t,k)
            for d,v in ((0,i+1),(delta,-(i+1))):
                old=bit(t-1,k-d)
                clause(v,new,-old)
                clause(v,-new,old)
        if u[t]:
            clause(bit(t,c))
    seen=set()
    for s in exclude:
        e=frozenset(s)
        check(e not in seen and feasible(raw,s),"invalid excluded solution")
        seen.add(e)
        clause(*(-i-1 if i in e else i+1 for i in range(n)))
    return n+1+c*len(u),a


def lrat(initial,path):
    """Sound subset of LRAT. Retain earlier derived consequences forever.
    Accept only steps verified by unit propagation. Reject negative hints.
    """
    db=dict(enumerate(initial,1))
    steps=0
    proof=False
    digest=sha256()
    with open(path,'rb') as f:
        for row in f:
            digest.update(row)
            if b" d " in row:
                continue
            k,*arr=map(int,row.split())
            check(k not in db and k>0 and arr and arr[-1]==0,"clause id")
            j=arr.index(0)
            clause=arr[:j]
            false=set(clause)  # falsify candidate clause
            clash=any(-z in false for z in clause)
            for h in arr[j+1:-1]:
                if clash:break
                check(h>0 and h in db,"unsupported hint")
                unit=0
                for lit in db[h]:
                    if lit in false:continue
                    check(-lit not in false and unit in (0,lit),"non-unit hint")
                    unit=lit
                if not unit:
                    clash=True
                else:
                    false.add(-unit)
            check(clash,"unproved clause")
            db[k]=tuple(clause)
            steps+=1
            proof|=not clause
    check(proof,"no empty clause")
    return steps,digest.hexdigest()


def more(raw,cert,exclude,exe="cadical",timeout=90):
    n,rows=dimacs(raw,cert,exclude)
    body=("p cnf %d %d\n"%(n,len(rows))+
          "".join(" ".join(map(str,t))+" 0\n" for t in rows)).encode()
    with TemporaryDirectory(prefix='twin-cnf-') as folder:
        file=Path(folder)/"query.cnf"
        path=Path(folder)/"proof.lrat"
        file.write_bytes(body)
        p=subprocess.run([exe,"-q","--plain","--lrat","--no-binary",str(file),str(path)],
                         stdout=subprocess.PIPE,timeout=timeout)
        data=dict(variables=n,clauses=len(rows),formula=sha256(body).hexdigest())
        if p.returncode==10:
            x={int(k) for line in p.stdout.splitlines() if line.startswith(b'v ')
               for k in line.split()[1:]}
            check(all(any(z in x for z in c) for c in rows) and
                  all(-z not in x for z in x if z),"wrong model")
            hit=tuple(j for j in range(len(raw.size)) if j+1 in x)
            check(feasible(raw,hit) and all(set(hit)!=set(s) for s in exclude),"bad new selection")
            return hit,data
        check(p.returncode==20 and b"UNSATISFIABLE" in p.stdout,"no unsat report")
        data["steps"],data["proof"]=lrat(rows,path)
        return None,data
