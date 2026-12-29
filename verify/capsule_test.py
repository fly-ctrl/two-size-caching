"""Finite falsification of the compact common construction."""
from argparse import ArgumentParser
from collections import Counter
from dataclasses import replace
from itertools import product, combinations_with_replacement
from random import Random
import json
from capsule import Formula, Spec, build, switch
from capsule_dp import decision
from certify import check, lp_check, endpoints


def run(raw, keep, pos, loss, stats):
    a,b=endpoints(raw)
    board=[None]*raw.capacity
    alive=set()
    bill=hits=0
    for t,i in enumerate(raw.word):
        hit=i in alive
        check(hit==(t==b[i] and i in keep),"spurious hit")
        if hit:
            hits+=1
        else:
            bill+=raw.price[i]
            if i not in keep and not raw.forced:continue
            if i not in keep:stats['temporary']+=1
            d,h=raw.size[i],pos[i]
            check(0<=h and h%d==0 and h+d<=len(board),"alignment")
            check(all(j is None for j in board[h:h+d]),"collision")
            board[h:h+d]=[i]*d
            alive.add(i)
        if b[i]==t or i not in keep:
            d,h=raw.size[i],pos[i]
            check(all(j==i for j in board[h:h+d]),"moved")
            board[h:h+d]=[None]*d
            alive.remove(i)
    check(bill==raw.budget+loss and hits==len(keep) and not alive,"wrong bill")
    stats['address_runs']+=1
    stats['requests']+=len(raw.word)


def verify(N,x,stats,*,dense=False,choices=None):
    f,s=N.F,N.s
    n,k,Nc=f.width,f.bands,len(f.neg)+len(f.pos)
    J=2*s.h*k+2*s.m*n+3*Nc*(2*n*(s.h*(s.m+s.h)+s.m+2*s.h)-1)
    T=2*s.y+s.x+3*Nc*(s.h*(s.x+s.y)+s.x+2*s.y)
    check(len(N.jobs)==J and N.T==T and N.target*s.a*s.b==k*s.L*T,"shape")
    check(sum(j.stage=="back" for j in N.jobs)==3*Nc,"returns")
    for j in N.jobs:
        check((j.end[0]-j.start[0])*j.d==s.a*s.b*s.cost(j.d),"duration")
        check(0<=min(j.start[1],j.end[1]) and max(j.start[1],j.end[1])<=n+3,"bounds")
    keep,pos,loss=N.schedule(x,choices)
    for mode in (False,True):
        raw=N.raw(mode)
        if not mode:w=raw
        check(raw==replace(w,forced=mode) and raw.budget>=0,"same words")
        p=N.lp(mode)
        check(not mode or p[0]==p0,"same primal")
        p0=p[0]
        d=lp_check(raw,*p,dense=dense)
        check(d['value']==N.target and all(v==j.d or j.copy>0
              for v,j in zip(p0,N.jobs,strict=True)),"tied jobs")
        stats['primal_dual']+=1
        stats['rank_mod2']+=dense
        stats['fractional']+=d['partial']
        run(raw,keep,pos,loss,stats)
        stats['near_optimal']+=int(loss==s.ca)
        stats['exact']+=int(loss==0)
    stats['constructed']+=1
    return loss


def oracle(N,stats):
    s=N.s
    jobs=[(e.start,e.end,e.d) for e in N.jobs]
    fee=[s.cost(e.d) for e in N.jobs]
    sol=decision(jobs,fee,s.a*s.b,N.T,N.capacity,N.target,stats)
    stats['interval_oracle']+=1
    stats['NO']+=int(not sol)
    return sol


def test(full):
    stats=Counter()
    rng=Random(322863)
    v=2
    xx=list(product(range(2),repeat=v))
    triples=list(product(range(v),repeat=3))
    for p,q in product(triples if full else triples[::4],repeat=2):
        f=Formula(v,(p,),(q,))
        ans=next((x for x in xx if all(f.options(x))),None)
        N=build(f)
        check(oracle(N,stats)==(ans is not None),"exact decision")
        check((verify(N,ans or (0,0),stats)==0)==(ans is not None),"word decision")
    f=Formula(1,((0,0,0),),((0,0,0),))
    for s in [Spec(), Spec(1,2,1,2), Spec(2,3), Spec(2,3,2,3), Spec(2,3,1,5)]+(
            [Spec(3,4),Spec(3,4,3,4),Spec(4,6,2,8),Spec(1,3,3,2)] if full else []):
        for extra in (False,True):
            N=build(f,s,extra=extra)
            check(oracle(N,stats)==extra,"double return control")
            if not extra:
                check(verify(N,(0,),stats,dense=True)==s.ca,"one extra miss")
    g=Formula(2,((1,1,1),),((1,1,0),(0,1,1)))
    for reset in (False,True):
        check(oracle(build(g,reset=reset),stats)==reset,"reset control")
    # Wrong service tie order must fail on some skipped job.
    N=build(g)
    keep,pos,loss=N.schedule((1,0))
    check(loss==0,"SAT control")
    for opt in [dict(early=True),dict(wrong=True)]:
        try:
            run(N.raw(True,**opt),keep,pos,0,Counter())
        except AssertionError as exc:
            check(str(exc)=="collision","unexpected tie mutation")
        else:
            raise AssertionError("broken tie order escaped")
        stats["mutation_blocked"]+=1
    verify(build(Formula(0,(),())),(),stats)
    for v in (1,2):
        triples=list(combinations_with_replacement(tuple(range(1,v+1))+
                    tuple(range(-v,0)),3))
        for rows in combinations_with_replacement(triples,2):
            sx=any(all(any(y[abs(i)-1]==(i>0) for i in row) for row in rows)
                   for y in product((0,1),repeat=v))
            f,x=switch(v,rows)
            check(len([j for j in f.options(x) if not j])==1,"near SAT")
            sy=any(all(f.options(y)) for y in product((0,1),repeat=f.v))
            check(sx==sy,"switch")
            stats['switch']+=1
            if full and stats['switch']%37==0 or stats['switch']==2:
                check(verify(build(f),x,stats)==1,"promise")
    for t in range(95 if full else 12):
        v=rng.randrange(1,6)
        def side():
            return tuple(tuple(rng.randrange(v) for _ in range(3)) for _ in range(rng.randrange(4)))
        f=Formula(v,side(),side())
        a=rng.randrange(1,5)
        s=Spec(a,rng.randrange(a+1,8),rng.randrange(1,7),rng.randrange(1,7))
        x=tuple(rng.randrange(2) for _ in range(v))
        choices=[rng.randrange(3) for _ in f.clauses()]
        loss=sum(i not in row for i,row in zip(choices,f.options(x)))*s.ca
        check(verify(build(f,s),x,stats,choices=choices)==loss,"schedule")
    return dict(result="PASS",stats=stats)


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--full",action="store_true")
    print(json.dumps(test(p.parse_args().full),indent=2,sort_keys=True))
