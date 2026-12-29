"""Cross-read two-price cells from signed triples, down to every endpoint.

Lean supplies explicit prefix ordinals and the unranked body tags with their
serial numbering. This reader ranks those tags, splices by ordinals and compares
the resulting literal request word, costs, capacity and LP shares to Python.
Runs use small alphabets, normalized to relatively prime sizes.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from pathlib import Path
from random import Random
import json
import subprocess
from rays import Spec, construction, delta
from certify import check


def cases(extended):
    for a,b in ([(1,2),(2,3),(3,4),(3,5)] if extended else [(1,2),(2,3)]):
        for A,B in [(1,1),(a,b),(a,b+1)]:
            yield Spec(a,b,A,B),0,[]
    yield Spec(1,2,1,1),1,[(1,1,1),(-1,-1,-1)]
    yield Spec(1,2,1,3),2,[(1,-2,1)]
    if extended:
        rng=Random(83145)
        for a,b,A,B,v in [(1,3,2,1,3),(1,2,2,4,2),(2,3,4,5,1),(2,3,2,4,2)]:
            row=tuple(rng.choice([-1,1])*rng.randrange(1,v+1) for _ in range(3))
            yield Spec(a,b,A,B),v,[row]


def encode(s,v,phi):
    # Lean swaps index v with 0. Python puts z first and follows it by
    # x_1,...,x_v. Feed x_i to Lean at zero-based index i mod v.
    i=s.m+(-pow(s.a,-1,s.b))%s.b
    j=(2*s.L-1-s.a*i)//s.b
    row=[2*(abs(l)%v)+int(l<0) for c in phi for l in c]
    return ",".join(map(str,[s.a,s.b,s.ca,s.cb,v,i,j]+row))


def compare(s,v,phi,got,out):
    data=construction(v,phi,s)
    N=data.base
    raw=N.raw()
    head,pre,terms=got
    C,U,V,D,k,m,J,coef=head
    check((C,U,V,D,J)==(N.capacity,*data.counts,delta(s),len(N.jobs)),
          ("costs",head,s,phi))
    check(J<=coef*(v+1+len(phi))**2,"quadratic")
    d=len(pre)//3
    pos=[]
    sizes=[]
    lp=[]
    it=iter(pre)
    for i,(l,r,z) in enumerate(zip(it,it,it,strict=True)):
        sizes.append(z)
        lp.append(z)
        pos.extend((t+m*(t>=k),i) for t in (l,r))
    body=[]
    it=iter(terms)
    for i,(l,r,z,c,x) in enumerate(zip(it,it,it,it,it,strict=True),d):
        sizes.append(z)
        check(c==s.cost(z),"charge")
        lp.append(x)
        body.extend([(l,i),(r,i)])
    check(m==sum(x<=9 for x,_ in body),"first cut")
    for t,(_,i) in enumerate(sorted(body)):
        pos.append((t+(k if t<m else 2*d),i))
    ordered=sorted(pos)
    check([t for t,i in ordered]==list(range(2*J)),"positions")
    check(tuple(sizes)==raw.size,("sizes",s,v,phi))
    check(tuple(i for t,i in ordered)==raw.word,("literal word",s,v,phi))
    check(lp==N.lp()[0]==N.lp(True)[0],("lp amounts",s,v,phi))
    out.update(words=1,prefix=d,body=J-d,shares=J,requests=2*J,
               signed=int(bool(phi)),integers=len(head)+len(pre)+len(terms))


def read(folder,extended):
    stats=Counter()
    digest=sha256()
    seq=list(cases(extended))
    for i in range(0,len(seq),8):
        sub=seq[i:i+8]
        args=[encode(*p) for p in sub]
        cmd=["lean","-j","2","-DwarningAsError=true","--run","RaysPrint.lean",*args]
        ps=subprocess.run(cmd,cwd=folder,stdout=subprocess.PIPE,text=True)
        if ps.returncode:raise RuntimeError((ps.returncode,ps.stdout[-900:]))
        for p,arg,line in zip(sub,args,ps.stdout.splitlines(),strict=True):
            compare(*p,json.loads(line),stats)
            digest.update((arg+" "+line+"\n").encode())
    return dict(stats,sha256=digest.hexdigest(),result="PASS")


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--extended",action="store_true")
    parser.add_argument("--lean-dir",type=Path,default=Path(__file__).resolve().parents[1]/"lean")
    args=parser.parse_args()
    print(json.dumps(read(args.lean_dir,args.extended),sort_keys=True,indent=2))
