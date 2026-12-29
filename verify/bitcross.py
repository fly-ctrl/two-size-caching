#!/usr/bin/env python3
"""Compare unary graph files and selected symbolic-machine executions against Lean.

Uses the actual phase transitions on product letters. The executable tests
do not enumerate the huge finite natural-number table or synthesize all the
polynomial-time compilers quantified over by the proofs.
"""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import subprocess
from model import Spec, build
from certify import check


def unary(xs):
    return "".join("0"*v+"1" for v in xs)


def graph_cases(large):
    for spec in (Spec(),Spec(1,2,1,2),Spec(2,3,3,1)):
        yield 1,(),1,spec
    if large:
        yield 2,(),1,Spec(1,2,4,3)
        yield 2,((1,2),),1,Spec()
        yield 2,((1,2),),2,Spec()
        yield 2,((1,2),),1,Spec(2,4,1,5)
        yield 3,((1,3),),2,Spec(1,2,1,2)


def graph(n,e,k,s):
    a=build(n,e,k,s)
    b,f=a.raw(),a.raw(True)
    mask=sum(1<<((i-1)*n+j-1) for i,j in e)
    args=','.join(map(str,[n,mask,k,s.a,s.b,s.ca,s.cb]))
    m=len(b.size)
    left=[b.word.index(j) for j in range(m)]
    right=[len(b.word)-1-b.word[::-1].index(j) for j in range(m)]
    files=[unary([b.capacity,a.target,m,*b.size,*left,*right])]
    for r in (b,f):
        files.append(unary([r.capacity,r.budget,len(r.size),*r.size,*r.word]))
    return 'graph:'+args,files


def local(k):
    # Out to k, handle a test or output, return and leave the back state.
    return 2*k+2


def shift(i,j):
    # The old marker is lifted at i and painted back at j.
    return i+j+3


def length(n):
    return sum(local(i)+shift(i,i+1) for i in range(n))+local(n)


def flip(x,k):
    n=len(x)
    m=[n,n+1,max(0,n-1)][k]
    y=x.ljust(m,"0")[:m].translate(str.maketrans("01","10"))
    # Sequences incur an explicit two-step control transfer.
    t=1+2+length(n)+2+(shift(n,m) if k else 2)
    t+=2*(m+1)+sum(2+shift(i+1,i)+2*local(i) for i in range(m))
    t+=1+2*max(m,n)+2
    return t,max(m,n),1,y


def echo(x):
    n=len(x)
    t=1+4+length(n)
    t+=sum(3*local(i)+2+shift(i,i+1) for i in range(n))+local(n)
    t+=2*(n+1)+sum(shift(i+1,i) for i in range(n))
    t+=1+2*n+2
    return t,n,1,x


def match(x,g):
    n,m=len(x),len(g)
    mismatch=0
    t=1+2*m+2+2+length(n)+2*(n+1)
    for i in reversed(range(n)):
        t+=2+shift(i+1,i)+2*local(i)
        if x[i]==(g[i] if i<m else "0"):
            t+=2
        else:
            t+=shift(mismatch,mismatch+1)
            mismatch+=1
    return t+1,max(n,m),int(mismatch==0),""


def words(k):
    return [''.join(a) for n in range(k+1) for a in product("01", repeat=n)]


def compare(lean_dir,extended):
    graphs=[graph(*a) for a in graph_cases(extended)]
    binary=words(8 if extended else 4)
    actions=[]
    for x in words(5 if extended else 3):
        actions.append(("copy:"+x,echo(x)))
        for d in range(3):
            actions.append((f"flip:{x}:{d}",flip(x,d)))
    for x,g in product(words(4 if extended else 2),repeat=2):
        actions.append((f"match:{x}:{g}",match(x,g)))
    args=[s for s,_ in graphs]+['read:'+s for s in binary]+[s for s,_ in actions]
    p=subprocess.run(['lean','-j','2','-DwarningAsError=true','--run','BitPrint.lean',*args],
                     text=True,cwd=lean_dir,stdout=subprocess.PIPE)
    if p.returncode:
        raise RuntimeError(p.stdout[-1200:])
    rows=p.stdout.splitlines()
    check(len(rows)==3*len(graphs)+len(binary)+len(actions),"output count")
    stream=iter(rows)
    for s,v in graphs:
        for i,out in enumerate(v):
            check(next(stream)==out,("unary certificate mismatch",s,i))
    for s in binary:
        check(json.loads(next(stream))==list(map(len,s.split("1")[:-1])),("decoder",s))
    for s,v in actions:
        line=next(stream)
        check(line==','.join(map(str,v)),("symbolic tape",s,v,line))
    return dict(graphs=len(graphs),files=3*len(graphs),
        unary_bits=sum(len(w) for _,f in graphs for w in f),decoder_tests=len(binary),
        machine_runs=len(actions),rejections=sum(1-v[2] for _,v in actions),
        transitions=sum(v[0] for _,v in actions),
        sha256=sha256(p.stdout.encode()).hexdigest(),result="PASS")


if __name__ == "__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--lean-dir",type=Path,default=Path(__file__).resolve().parents[1]/"lean")
    p.add_argument("--extended",action="store_true")
    a=p.parse_args()
    print(json.dumps(compare(a.lean_dir,a.extended),sort_keys=True,indent=2))

