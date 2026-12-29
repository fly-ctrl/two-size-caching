"""Check the Lean dynamic table and calibrated integer counts."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import product
from math import gcd
from pathlib import Path
from random import Random
import json
import subprocess

from tally import Spec, tariff
from amount_test import laws
from certify import check


def cases(full):
    rng=Random(35367627)
    sizes=[(a,b) for b in range(2,7 if full else 4) for a in range(1,b)]
    for a,b in sizes:
        for A,B in product(range(1,9 if full else 4),repeat=2):
            u=A*B
            n=rng.randrange(18)
            m=n+u
            g=gcd(A,B)
            V=(4*u+g*rng.randrange(301))*m
            yield Spec(a,b,A,B),V,m,rng.randrange(n+1)


def arg(s,V,m,q):
    return ",".join(map(str,(s.a,s.b,s.ca,s.cb,V,m,q)))


def compare_one(s,V,m,q,pair,c):
    (sigma,genus,rate,Z,n,q0,x,y),table=pair
    p=tariff(s)
    A,B=s.ca,s.cb
    check((sigma,genus,rate)==(p.sigma,p.genus,p.slope),"constants")
    check((q0,Z,n)==(q,p.measure(V,m),p.count(V,q)),"calibration")
    check((n>>p.bit)&1==q%2,"correct digit")
    check(V+x*A+y*B==Z and A<=y<2*A and x*A>=V+y*B,"tail")
    U=A*B
    # A third computation. Take every positive shift and repeatedly add
    # one, two, four, ... generators by literal sumset squaring.
    coin,loss=laws(s,U+sigma)
    start={d for d in range(U+1) if loss[d+sigma]}
    reach=set(start)
    while True:
        new={u+v for u in reach for v in reach if u+v<=U}
        if new==reach:break
        reach=new
    check(table==sorted(reach)==[j for j,t in enumerate(p.sums) if t is not None],"closure")
    check(genus==sum(2-coin[k]-int(k in reach) for k in range(0,U,p.unit)),"holes")
    c["fees"]+=1
    c["table_cells"]+=U+1
    c["strict_closures"]+=start!=reach
    c["lattice"]+=p.unit>1
    c["even_slope"]+=p.slope%2==0


def compare(folder,full):
    stats=Counter()
    seq=list(cases(full))
    h=sha256()
    for i in range(0,len(seq),240):
        sub=seq[i:i+240]
        run=subprocess.run(["lean","-j","2","-DwarningAsError=true","--run","TallyPrint.lean",
                       *(arg(*t) for t in sub)],cwd=folder,text=True,stdout=subprocess.PIPE)
        if run.returncode:raise RuntimeError(run.stdout[-600:])
        for t,out in zip(sub,run.stdout.splitlines(),strict=True):
            compare_one(*t,json.loads(out),stats)
            h.update((arg(*t)+" "+out+"\n").encode())
    return dict(stats,result="PASS",sha256=h.hexdigest())


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--extended",action="store_true")
    parser.add_argument("--lean-dir",type=Path,default=Path(__file__).resolve().parents[1]/"lean")
    args=parser.parse_args()
    print(json.dumps(compare(args.lean_dir,args.extended),sort_keys=True,indent=2))
