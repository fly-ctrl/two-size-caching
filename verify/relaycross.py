"""Exact differential tests for the direct bit reductions and static verifier.

Only sorted file generation and individual witness checking run in Lean.
No extraction of a machine quantified over in the existence proof is used.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import permutations, product
import json
from pathlib import Path
from random import Random
import subprocess

from capsule import Spec, build, check, switch
from capsule_test import run as replay


def specs():
    return [Spec(),Spec(1,2,1,2),Spec(2,3,1,1),Spec(2,4,7,3),
            Spec(4,6,2,3),Spec(1,3,4,2),Spec(3,5,1,2)]


def files(s,v,G,stats):
    F,x=switch(v,G)
    N=build(F,s)
    r=N.raw()
    m=len(r.size)
    end=[-1]*(m*2)
    for t,i in enumerate(r.word):
        k=i if end[i]==-1 else i+m
        check(end[k]==-1,"third visit")
        end[k]=t
    check(-1 not in end,"one visit")
    path=[r.capacity,N.target,m,*r.size,*end]
    cache=[r.capacity,r.budget,m,*r.size,*r.word]
    lp=list(N.lp()[0])
    check(lp==list(N.lp(True)[0]),"forced vertex")
    late=N.schedule(x)
    hits,d,loss=N.schedule(x,early_tail=True)
    check(loss==s.ca,"wrong gap")
    tokens=[2*h+(i in hits) for i,h in enumerate(d)]
    for u in (False,True):
        replay(N.raw(u),*late,stats)
        replay(N.raw(u),{i for i,h in enumerate(tokens) if h%2},[h//2 for h in tokens],loss,stats)
    return [path,cache,lp,tokens]


def serialize(*args):
    return ",".join(map(str,args))


def params(s):
    return s.a,s.b,s.ca,s.cb


def outputs(full,stats):
    samples=[(specs()[0],0,[],True),(specs()[1],0,[],False)]
    if full:
        samples += [(s,0,[],False) for s in specs()[2:]]
        samples += [(specs()[1],1,[],True),(specs()[0],1,[(1,-1,1)],False),
                    (specs()[1],1,[(1,1,1),(-1,-1,-1)],False)]
    for s,v,G,bits in samples:
        nums=files(s,v,G,stats)
        arg=serialize(*params(s),int(bits),v,*(2*(abs(i)-1)+int(i<0) for c in G for i in c))
        yield arg,bits,nums


def checker(s,C,Z,d,word,home,states,forced):
    """Explicit sets and physical cells, using the real two-visit service times."""
    n=len(d)
    if C<s.b or set(d)!={s.a,s.b} or Counter(word)!=Counter(list(range(n))*2):
        return 0
    if states[0]:return 0
    bill=0
    for t,q in enumerate(word):
        if q not in states[t]:bill+=s.cost(d[q])
        after=states[t+1]
        if after-(states[t]|{q}):return 0
        occupied=set()
        for j in after|({q} if forced else set()):
            l=home[j]
            if l%d[j] or l+d[j]>C:return 0
            for cell in range(l,l+d[j]):
                if cell in occupied:return 0
                occupied.add(cell)
    return int(bill<=Z)


def case(s,C,Z,d,w,home,states):
    n=len(d)
    a=serialize(*params(s),2,n,C,Z,len(w),*d,*w,*home,
                *(int(i in e) for e in states for i in range(n)))
    return a,[checker(s,C,Z,d,w,home,states,f) for f in (False,True)]


def schedules(full):
    for w in sorted(set(permutations([0,1,0,1]))):
        for keep in product(range(2),repeat=2):
            todo=Counter(w)
            states=[set()]
            for i in w:
                todo[i]-=1
                states.append({j for j in range(2) if keep[j] and todo[j]==1})
            for C in ([1,2,3,4] if full else [2,3]):
                for home in product(range(C+1),repeat=2):
                    for Z in ([1,2,3,4] if full else [3]):
                        yield case(Spec(),C,Z,[1,2],w,home,states)

    r=Random(936002)
    for k in range(3000 if full else 360):
        s=r.choice(specs())
        n=r.randrange(2,7)
        C=r.randrange(s.b,2*s.b+s.a+1)
        d=[s.a,s.b]+r.choices([s.a,s.b],k=n-2)
        r.shuffle(d)
        w=list(range(n))*2
        r.shuffle(w)
        home=[e*r.randrange(C//e) for e in d]
        Z=r.randrange(1,2*sum(map(s.cost,d))+2)
        states=[set()]
        for i in w:
            states.append({j for j in states[-1]|{i} if r.randrange(2)})
        if k%3==0:
            states=[set() for _ in states]
            Z=2*sum(map(s.cost,d))
        kind=k%11
        if kind==0:states[0]={0}
        if kind==1:states[1].add((w[0]+1)%n)
        if kind==2:w[0]=n+r.randrange(2)
        if kind==3:w.pop()
        if kind==4:d[0]=s.b+1
        if kind==5:home[w[0]]=C
        if kind==6:home[d.index(s.b)]=1
        if kind==7:Z=0
        yield case(s,C,Z,d,w,home,states)
    yield case(Spec(),2,0,[],[],[],[set()])
    yield case(Spec(),2,2,[1],[0,0],[0],[set(),set(),set()])


def unary(xs):
    return "".join("0"*j+"1" for j in xs)


def compare(folder,full):
    stats=Counter()
    digest=sha256()
    def run(batch):
        u=subprocess.run(["lean","-j","2","-DwarningAsError=true","--run","RelayPrint.lean",
                          *(a for a,_ in batch)],cwd=folder,text=True,stdout=subprocess.PIPE)
        if u.returncode:
            raise RuntimeError((u.returncode,u.stdout[-500:]))
        for (a,want),line in zip(batch,u.stdout.splitlines(),strict=True):
            check(json.loads(line)==want,("witness",a,want,line))
            stats['verdict_' + "".join(map(str,want))]+=1
            digest.update((a+" "+line+"\n").encode())
            stats["witnesses"]+=1
    batch=[]
    for x in schedules(full):
        batch.append(x)
        if len(batch)==700:run(batch);batch=[]
    if batch:run(batch)
    for k in ('00','10','11'):
        check(stats['verdict_'+k],"missing "+k)
    check(not stats['verdict_01'],"forced only")
    for a,bits,nums in outputs(full,stats):
        u=subprocess.run(["lean","-j","2","-DwarningAsError=true","--run","RelayPrint.lean",a],
                         cwd=folder,text=True,stdout=subprocess.PIPE)
        if u.returncode:raise RuntimeError((u.returncode,u.stdout[-500:]))
        if bits:
            check(u.stdout.splitlines()==list(map(unary,nums)),("bits",a))
            stats['unary_bits']+=len(u.stdout)-4
            stats['binary_quadruples']+=1
        else:
            check(json.loads(u.stdout)==nums,("files",a))
            stats['field_quadruples']+=1
        digest.update((a+" "+u.stdout).encode())
        stats['fields']+=sum(map(len,nums))
        stats['jobs']+=len(nums[2])
    return dict(stats,result="PASS",sha256=digest.hexdigest())


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--extended",action="store_true")
    parser.add_argument("--lean-dir",type=Path,default=Path(__file__).resolve().parents[1]/"lean")
    args=parser.parse_args()
    print(json.dumps(compare(args.lean_dir,args.extended),sort_keys=True,indent=2))
