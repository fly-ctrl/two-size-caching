"""Replay the daily Lean variant, separate from the compact Python printer.

The cross-check imports pre-ranking lists for the two interleaved parts. A
Python construction verifies the lists, merges them, and checks LP and
address plans on the resulting raw word. Costs use exact integer units.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import product
from math import gcd
from pathlib import Path
from random import Random
import json
import subprocess

from amounts import Spec, Job, Change, Pre, assemble, layer, canonical
from amount_test import laws
from capsule import Formula
from capsule_test import run
from certify import check, lp_check


def arg(s, *u):
    return ",".join(map(str, [s.a, s.b, s.ca, s.cb, *u]))


def arithmetic(full):
    specs = [(a,b) for b in range(2,7) for a in range(1,b)]
    rng = Random(42819)
    for a,b in (specs if full else specs[:3]):
        for A,B in product(range(1, (7 if full else 4)+1), repeat=2):
            g = gcd(A,B)
            H = rng.randrange(12)*A + rng.randrange(13)*B
            Z = 2*(H+2*A*B) + rng.randrange(21)*g
            yield Spec(a,b,A,B),H,Z


def calc(s, H, Z, output, c):
    (d,n,x,y),positions = output
    A,B=s.ca,s.cb
    coin,loss=laws(s,Z)
    check(positions==[k for k in range(1,A*B+1) if loss[k]], "finite table")
    check(d==positions[0], "minimum")
    check(n==sum(u&v for u,v in zip(coin[:Z],loss[Z:0:-1],strict=True)), "count")
    low,high,_=canonical(s)
    check(n+len(low)+len(high)==Z//gcd(A,B), "exception sets")
    # More than one residue modulo A can work when gcd(A,B)>1.
    choices={(t//A,i) for i in range(A,2*A)
             if (t:=Z-H-i*B)%A==0 and t>=H+i*B}
    check((x,y) in choices,"tail counts")
    c["fees"]+=1
    c["lower_tests"]+=Z
    c["nonunique"]+=len(choices)>1


def signed(v, rows, n):
    # Reproduce the exchange of the flag and zero in the proof.
    k=v+n
    m=k+1+len(rows)
    def renamed(i):
        q,r=divmod(i,2)
        return 2*(k if q==0 else 0 if q==k else q)+r
    neg=tuple((2*i,2*i+1,2*i+1) for i in range(m))
    pos=list(neg)
    for t,(a,b,c) in enumerate(rows,start=k+1):
        pos.extend(((renamed(a),renamed(b),2*t),(2*t+1,renamed(c),0)))
    return Formula(2*m,neg,tuple(pos))


def prepare(s):
    d=min(canonical(s)[2].values())
    runs,U=layer(s,d)
    g=gcd(s.x,s.y)
    trips=[(l*g,r*g,c,int(red)) for l,r,c,red in runs]
    i=s.m+(-pow(s.h,-1,s.m))%s.m
    j=(2*s.L-gcd(s.a,s.b)-s.a*i)//s.b
    return d,trips,U*g,i,j


def emit(s,v,rows):
    d,J,T,i,j=prepare(s)
    n=len(J)
    f=signed(v,rows,n)
    p=arg(s,2,T,f.v//2,i,j,*(k for t in J for k in t))
    q=arg(s,1,v,n,*(k for t in rows for k in t))
    return (p,q),(f,s,d,J,T,i,j)


def pre(s,f,d,J,T,i,j,receipt,c):
    (k,cut,n,count),X,Y,flat=receipt
    check(n==len(J) and k==f.bands>=4*n+5,"equipment")
    L,a,b=s.L,s.a,s.b
    A=n+2
    B=k-1-2*n-A
    W=(A+B)*L
    spare=(k-1)*L
    pool={a:W,b:W+n*L}
    keep={r:set() for r in (1,-1)}
    addr={r:[] for r in keep}
    jobs=[]
    def append(t,l,u,h,size,tag):
        check(0<=t<u<=T,"job span")
        jobs.append(Job((t,l),(u,h+int(u==T and h>0)),size,tag,0,1,-3))
    for p,(l,h,z,red) in enumerate(J):
        append(l,2,h,2,z,"long")
        for r in keep:
            ok=red==(r==1)
            if ok:keep[r].add(p)
            addr[r].append(pool[z]+p*z if ok else spare)
    # Empty slots in the two reservations receive the shared short jobs.
    for z,m,V,e,printed in ((a,s.m,A,i,X),(b,s.h,B,j,Y)):
        check(len(printed)==T,"every day")
        for t in range(T):
            gap={}
            for r in keep:
                busy={p for p,(l,h,u,red) in enumerate(J)
                      if p in keep[r] and u==z and l<=t<h}
                gap[r]=[pool[z]+p*z for p in range(n*m) if p not in busy]
            w=V*m+len(gap[1])
            check(printed[t]==w,"daily jobs")
            for r in keep:
                keep[r].update(range(len(jobs),len(jobs)+w))
                u=w-len(gap[r])
                check(u*z>=2*L,"public slots")
                if r==-1 and t+1==T:
                    outer=([h*a for h in range(e)]+[2*L+h*a for h in range(u-e)]
                        if z==a else
                        [2*L-(h+1)*b for h in range(e)]+[W-(h+1)*b for h in range(u-e)])
                else:
                    outer=[h*a if z==a else W-(h+1)*b for h in range(u)]
                addr[r].extend(outer+gap[r])
            for h in range(w):append(t,2,t+1,0 if h<e else 2,z,"daily")
    for t in range(T):
        for h in range(s.h):
            for r in keep:
                addr[r].append(spare+h*b)
                keep[r].add(len(jobs))
            append(t,3,t+1,1,b,"spare")
    check(count==len(jobs),"prefix count")
    it=iter(flat)
    events=[]
    for p,(row,job) in enumerate(zip(zip(it,it,it,it,it,strict=True),jobs,strict=True)):
        l,u=job.start
        h,v=job.end
        v-=int(h==T and v>0)
        check(row==(8*l+2*u+1,8*h+2*v,job.d,int(p in keep[1]),int(p in keep[-1])),
              ("prefix",s,p,row,job))
        events.extend((z,p) for z in row[:2])
    check(sum(z<=8*T for z,p in events)==cut,"release order")
    Q=Pre(Change(d),A,B,n,n)
    c["daily_jobs"]+=count-n
    c["profiles"]+=n
    # The fallback sets each signed name to true, including dummy names.
    # Only the number of complementary pairs is relevant for this call.
    return assemble(f.v//2-1,(),s,Q,f,jobs,keep,addr,T),[p for z,p in sorted(events)],cut


def both(row, prefix, suffix, c):
    f,s,d,J,T,i,j=row
    N,E,u=pre(s,f,d,J,T,i,j,prefix,c)
    (C,H,U,r),flat=suffix
    n=len(E)//2
    check([C,H,U,r]==[N.capacity,N.body.target,N.body.T,2*s.h],"body values")
    x=N.lp()[0]
    events=[]
    it=iter(flat)
    for p,(row,q) in enumerate(zip(zip(it,it,it,it,it,strict=True),N.jobs[n:],strict=True),n):
        l,k=q.start
        h,w=q.end
        if q.test==-1:k=q.column
        b=int(q.copy==0)
        lo=5*((l-T)*(f.width+4)+k)+3+b
        hi=5*((h-T)*(f.width+4)+w)+2-b
        check(row==(lo,hi,q.d,s.cost(q.d),x[p]),("body",s,p,row,q,x[p]))
        events.extend((z,p) for z in row[:2])
    F=[p for z,p in sorted(events)]
    merged=tuple(E[:u]+F[:r]+E[u:]+F[r:])
    check(merged==N.raw().word,"interleave")
    possible=[]
    for u in product((0,1),repeat=f.v//2-1):
        bits=tuple(b for q in (0,*u) for b in (q,1-q))
        if all(f.options(bits)):possible.append(u)
    c["negative"]+=int(not possible)
    for mode in (False,True):
        raw=N.raw(mode)
        check(raw.word==merged,"same instance")
        check(lp_check(raw,*N.lp(mode))["value"]==N.target,"dual")
        c["vertices"]+=1
        run(raw,*N.schedule(None),c)
        if possible:run(raw,*N.schedule(possible[0]),c)
    c["words"]+=1
    c["jobs"]+=len(N.jobs)
    c["body"]+=len(N.jobs)-n
    c["above_gcd"]+=int(d>gcd(s.ca,s.cb))


def examples(full):
    for s in (Spec(),Spec(1,2,1,2),Spec(2,3,1,1),Spec(2,3,2,3)):
        yield s,0,[]
    yield Spec(),1,[(1,0,1)]
    if full:
        yield Spec(),1,[(0,0,0),(1,1,1)]
        yield Spec(1,2,1,2),2,[(0,3,2)]
        yield Spec(2,3,4,5),0,[]
        yield Spec(4,6,1,1),0,[]
        yield Spec(1,3,3,1),1,[]
        yield Spec(1,2,2,3),0,[]


def compare(folder,full):
    c=Counter()
    h=sha256()
    def call(args):
        p=subprocess.run(["lean","-j","2","-DwarningAsError=true","--run","AmountPrint.lean",*args],
                         cwd=folder,stdout=subprocess.PIPE,text=True)
        if p.returncode:raise RuntimeError(p.stdout[-700:])
        result=[]
        for a,line in zip(args,p.stdout.splitlines(),strict=True):
            h.update((a+" "+line+"\n").encode())
            result.append(json.loads(line))
        return result
    seq=list(arithmetic(full))
    for m in range(0,len(seq),275):
        sub=seq[m:m+275]
        output=call([arg(s,0,H,Z) for s,H,Z in sub])
        for t,o in zip(sub,output,strict=True):calc(*t,o,c)
    cols=[emit(*t) for t in examples(full)]
    for m in range(0,len(cols),3):
        sub=cols[m:m+3]
        output=iter(call([a for pair,t in sub for a in pair]))
        for _,t in sub:both(t,next(output),next(output),c)
    return dict(c,result="PASS",sha256=h.hexdigest())


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--extended",action="store_true")
    parser.add_argument("--lean-dir",type=Path,default=Path(__file__).resolve().parents[1]/"lean")
    args=parser.parse_args()
    print(json.dumps(compare(args.lean_dir,args.extended),sort_keys=True,indent=2))
