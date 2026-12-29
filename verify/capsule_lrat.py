"""Optional SAT refutation from the final two-visit word and day prices."""
from argparse import ArgumentParser
from subprocess import check_output
from shutil import which
import json
from proofcount import more
from capsule import Formula,Spec,build,check


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--solver",default="cadical")
    p.add_argument("--timeout",type=int,default=300)
    p.add_argument("--full",action="store_true")
    args=p.parse_args()
    exe=which(args.solver)
    if not exe:p.error("CaDiCaL not found")
    out=dict(solver=check_output([exe,"--version"],text=True).strip(),tests=[])
    F=Formula(1,((0,0,0),),((0,0,0),))
    for s in ([Spec(),Spec(1,2,1,2)]+([Spec(2,3,5,4)] if args.full else [])):
        for double in (False,True):
            N=build(F,s,extra=double)
            _,u,_,scale=N.lp()
            hit,data=more(N.raw(),(u,scale),[],exe,args.timeout)
            check((hit is not None)==double,"unexpected selection")
            out['tests'].append(dict(jobs=len(N.jobs),a=s.a,b=s.b,fee_a=s.ca,fee_b=s.cb,extra=double,
                sat=hit is not None,selected=hit,**data))
    out['result']="PASS"
    print(json.dumps(out,indent=2,sort_keys=True))


if __name__=="__main__":
    main()
