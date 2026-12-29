"""Generate the physical words in chronological order and check the bit files."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from random import Random
import json
import subprocess

from collar_test import bundle,check


def encode(values):
    columns=[bin(v)[2:] for v in values]
    return "".join("0"*(len(k)-1)+"1" for k in columns)+"".join(k[::-1] for k in columns)


def trials(full):
    rng=Random(3205)
    for a,b,A,B,C in [(1,2,1,1,2),(1,2,1,2,2),(2,5,3,1,6),
                      (4,5,2,7,10),(3,5,7,2,7),(6,8,6,8,13)]:
        for n in range(1,6 if full else 3):
            E=[p for p in combinations(range(n),2) if rng.randrange(4)==0]
            t=n if n%2==0 else n//2+1
            z=sum(1<<(i*n+j) for i,j in E)
            _,bill,d,w=bundle(a,b,A,B,C,n,t,E)
            yield [a,b,A,B,C,0,n,t,z],[C,bill,len(d),*d,*w]
    for a,b,A,B,C,n in ([(1,2,1,1,2,5),(1,2,1,2,2,7)] if full else []):
        t=C*B+1
        for v in (n-t,n-t+1):
            E=list(combinations(range(v+1),2))
            z=sum(1<<(i*n+j) for i,j in E)
            _,bill,d,w=bundle(a,b,A,B,C,n,t,E)
            yield [a,b,A,B,C,0,n,t,z],[C,bill,len(d),*d,*w]
    for z in range(300 if full else 25):
        a=rng.randrange(2,12)
        b=rng.randrange(a+1,2*a)
        C=rng.randrange(b,2*a)
        A,B=rng.randrange(1,12),rng.randrange(1,12)
        n=rng.randrange(1,15)
        d=[rng.choice((a,b)) for _ in range(n)]
        w=[rng.randrange(n) for _ in range(rng.randrange(80))]
        g=sum((A if d[j]==a else B) for i,j in enumerate(w) if i==0 or w[i-1]!=j)
        yield [a,b,A,B,C,1,n,*d,*w],g


def test(folder,full):
    rows=list(trials(full))
    H=sha256()
    stats=Counter()
    for start in range(0,len(rows),40):
        batch=rows[start:start+40]
        args=[",".join(map(str,x)) for x,r in batch]
        proc=subprocess.run(["lean","-j","2","-DwarningAsError=true",
                             "--run","CollarPrint.lean",*args],cwd=folder,
                            stdout=subprocess.PIPE,text=True)
        check(proc.returncode==0,proc.stdout[-1200:])
        H.update(proc.stdout.encode())
        data=iter(proc.stdout.splitlines())
        for x,y in batch:
            v=json.loads(next(data))
            check(v==y,"entries",x)
            if x[5]==0:
                b=next(data)
                check(b==encode(y),"bits",x)
                stats.update(outputs=1,visits=2*y[2],bits=len(b))
                if x[7]>x[4]*x[3]:
                    stats["threshold_above_C_times_B"]+=1
            else:
                stats.update(cheap=1,arbitrary_requests=len(x)-7-x[6])
        check(list(data)==[],"trailing")
    return dict(stats,result="PASS",sha256=H.hexdigest())


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--lean-dir",type=Path,default=Path(__file__).resolve().parents[1]/"lean")
    p.add_argument("--extended",action="store_true")
    args=p.parse_args()
    print(json.dumps(test(args.lean_dir,args.extended),indent=2,sort_keys=True))
