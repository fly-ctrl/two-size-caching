"""Independent constructions from monotone or signed triples, before ranking.

Compare every endpoint priority, size, fee and real LP occupation (printed in units) in the Lean enumeration to
the Python instance. Then rank with a plain tuple sort and run the schedule.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
from random import Random
import json
import subprocess

from capsule import Formula, Spec, build, switch, check
from capsule_test import run


def tests(full):
    specs=[Spec(),Spec(1,2,1,2),Spec(2,3,1,1),Spec(2,3,2,3)]
    if full:specs += [Spec(4,6,3,1),Spec(3,4,2,4),Spec(1,3,4,1),Spec(2,6,1,5)]
    for s in specs:
        yield s,0,0,0,[]
        yield s,1,1,0,[(0,0,0)]*2
        yield s,2,1,0,[(1,1,1),(1,1,0),(0,1,1)]
    for i,s in enumerate(specs[:(5 if full else 2)]):
        yield s,0,0,1,[]
        if i<3:yield s,1,0,1,[(1,1,1)]
    for p in product(range(2),repeat=3):
        for q in product(range(2),repeat=3):
            if full or q==(0,1,0):yield specs[sum(p)%2],2,1,0,[p,q]
    rng=Random(45433897)
    for i in range(25 if full else 4):
        n=rng.randrange(1,4)
        rows=[tuple(rng.randrange(n) for _ in range(3)) for _ in range(rng.randrange(1,5))]
        yield rng.choice(specs),n,rng.randrange(len(rows)+1),0,rows


def arg(s,v,k,m,L):
    return ','.join(map(str,[s.a,s.b,s.ca,s.cb,v,k,m]+[i for c in L for i in c]))


def one(s,v,k,m,L,got,stats):
    if m:
        F,x=switch(v,[tuple((-1 if i%2 else 1)*(i//2+1) for i in c) for c in L])
        stats['signed']+=1
    else:
        F=Formula(v,tuple(L[:k]),tuple(L[k:]))
        x=tuple(i%2 for i in range(v))
    N=build(F,s)
    head,vals=got
    check([N.capacity,N.target,N.T,len(N.jobs)]==head,"summary")
    d=F.width+4
    edges=[]
    it=iter(vals)
    tasks=list(zip(it,it,it,it,it,strict=True))
    xstar=N.lp(False)[0]
    check(xstar==N.lp(True)[0],"shared vertex")
    for i,(r,j) in enumerate(zip(tasks,N.jobs,strict=True)):
        c=int(j.copy==0)
        l,h=map(lambda t:5*(t[0]*d+t[1]),(j.start,j.end))
        check(r==(l+3+c,h+2-c,j.d,s.cost(j.d),xstar[i]),(F,s,i,r,j))
        edges.extend((z,i) for z in r[:2])
    order=tuple(j for z,j in sorted(edges))
    raw=N.raw(True)
    check(raw.word==order,"rank tie")
    keep,pos,loss=N.schedule(x)
    check(not m or loss==s.ca,"switch budget")
    run(raw,keep,pos,loss,stats)
    stats['integers']+=len(head)+len(vals)
    stats['amounts']+=len(xstar)
    stats['jobs']+=len(N.jobs)
    stats['words']+=1


def compare(folder,full):
    stats=Counter()
    h=sha256()
    seq=list(tests(full))
    for p in range(0,len(seq),35):
        sub=seq[p:p+35]
        ps=subprocess.run(["lean","-j","2","-DwarningAsError=true","--run","CapsulePrint.lean",
                           *(arg(*i) for i in sub)],cwd=folder,stdout=subprocess.PIPE,text=True)
        if ps.returncode:
            raise RuntimeError(str(ps.returncode)+" "+ps.stdout[-500:])
        for i,line in zip(sub,ps.stdout.splitlines(),strict=True):
            one(*i,json.loads(line),stats)
            h.update((arg(*i)+" "+line+"\n").encode())
    return dict(stats,result="PASS",sha256=h.hexdigest())


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--extended",action="store_true")
    parser.add_argument("--lean-dir",type=Path,default=Path(__file__).resolve().parents[1]/"lean")
    args=parser.parse_args()
    print(json.dumps(compare(args.lean_dir,args.extended),sort_keys=True,indent=2))
