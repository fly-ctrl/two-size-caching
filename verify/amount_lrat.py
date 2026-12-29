"""Optional word-only negative checks with LRAT and positive models.

The clauses here are homogeneous on two names. The first negative
clause holds if name zero is false. Both names are complementary
in our explicit assignments. The final positive clause in the
negative example can only hold when the first name is true.
"""
from argparse import ArgumentParser
from collections import Counter
import json
from shutil import which
from subprocess import check_output
from amounts import Spec, canonical, layout, issued
from capsule import Formula
from capsule_test import run
from certify import check, lp_check
from proofcount import more
from amount_test import choices


def case(s,t,solver,timeout,stats):
    bottom,top,rep=canonical(s)
    design=layout(s,rep.values())
    triple=(0,1,1)
    F=Formula(2,(triple,),(triple if t else (0,0,0),))
    A=issued(0,(),s,None,F,bottom,top,rep,design)
    ok=choices(A,() if t else None,stats)
    raw=A.raw()
    vals,prices,boxes,scale=A.point()
    lp_check(raw,vals,prices,boxes,scale)
    hit,data=more(raw,(prices,scale,boxes),[],solver,timeout)
    check((hit is not None)==t,"word status")
    if t:run(A.raw(True),*A.schedule(A.Z,()),stats)
    return dict(sizes=[s.a,s.b],fees=[s.ca,s.cb],capacity=raw.capacity,Z=A.Z,
                distinct=sum(ok),jobs=len(raw.size),sat=t,selection=hit,**data)


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--full",action="store_true")
    p.add_argument("--solver",default="cadical")
    p.add_argument("--timeout",type=int,default=180)
    args=p.parse_args()
    exe=which(args.solver)
    if not exe:p.error("CaDiCaL not found")
    stats=Counter()
    tests=[]
    for s in ([Spec(),Spec(1,2,1,2),Spec(1,2,2,3)] if args.full else [Spec()]):
        for t in (False,True):
            tests.append(case(s,t,exe,args.timeout,stats))
    print(json.dumps(dict(result="PASS",solver=check_output([exe,"--version"],text=True).strip(),
                          tests=tests,counts=stats),sort_keys=True,indent=2))


if __name__=="__main__":
    main()
