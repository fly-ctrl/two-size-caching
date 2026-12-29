"""Smallest alphabet loss at a common capacity with permanent addresses.

The prefix uses the signed interval synthesis in spectrum.py. Its two
address plans are computed separately. The suffix is the compact formula
test with just the first anchor altered.
"""
from collections import Counter,defaultdict
from dataclasses import dataclass, replace
from math import gcd
from capsule import Formula,Strip,Spec,Job,build,check
from spectrum import synth,sigma,verify,norm


def unlock(v,triples,pad):
    check(v>=0 and all(len(t)==3 and all(0<abs(x)<=v for x in t) for t in triples),"CNF")
    V=1+v+len(triples)
    n=max(2*V,pad)
    neg=tuple((2*i,2*i+1,2*i+1) for i in range(V))
    def idx(x):return 2*abs(x)+int(x<0)
    pos=list(neg)
    for i,(p,q,r) in enumerate(triples):
        t=2*(v+1+i)
        pos+=[(idx(p),idx(q),t),(t+1,idx(r),0)]
    return Formula(n,neg,tuple(pos))


def assign(F,v,triples,x):
    if x is None:
        bits=[1]*(1+v+len(triples))
    else:
        check(len(x)==v and all(q in (0,1) for q in x),"assignment")
        bits=[0,*x]+[int(x[abs(r)-1]==(r>0)) for p,q,r in triples]
    z=tuple(k for q in bits for k in (q,1-q))
    z+=(1,)*(F.v-len(z))
    check(all(F.options(z)),"false source")
    return z


def multiply(A,s):
    """Minimum number of dedicated bands for jobs appearing in A."""
    return (A[s.a]+s.m-1)//s.m,(A[s.b]+s.h-1)//s.h


@dataclass
class Pre:
    P: object
    A: int
    B: int
    fa: int
    fb: int

    @property
    def pad(self):
        return (self.A+self.B+1-4+2)//3


def design(s):
    P=synth(s)
    verify(P)
    counts={1:Counter(),-1:Counter()}
    for _,_,d,t,k in P.jobs():counts[t][d]+=k
    ra,rb=multiply(counts[1],s)
    fa,fb=multiply(counts[-1],s)
    la,lb=max(ra,fa),max(rb,fb)
    return Pre(P,ra+la+3,rb+lb+2,la,lb)


def prefix(Q,K):
    """Use ticks of length g*D. Every reserved slot can be used at a service."""
    P,A,fa,fb=Q.P,Q.A,Q.fa,Q.fb
    s=P.spec
    n=P.p*P.q
    g,h,m=norm(s)
    dt=g*P.D
    L,a,b=s.L,s.a,s.b
    C=K*L
    pre=[]
    homes={1:{},-1:{}}
    keep={1:set(),-1:set()}
    code={1:[], -1:[]}
    check(K>=Q.A+Q.B+1, "too few bands")
    reserve=C-L
    rad={a:0,b:(A-fa)*L}
    fad={a:reserve-(fa+fb)*L,b:reserve-fb*L}
    # Keep the same pure reserves for long jobs in both placements.
    starts={1:fad.copy(),-1:fad.copy()}
    for i,j,d,t,k in P.jobs():
        for r in range(k):
            q=len(pre)
            pre.append(Job((dt*i,1),(dt*j,1 if j<n else 3),d,"long",t,r,-3))
            keep[t].add(q)
            homes[t][q]=starts[t][d]
            homes[-t][q]=reserve
            starts[t][d]+=d
            code[t].append((i,j,d,q))
    check(starts[1][a]<=fad[b] and starts[1][b]<=reserve and
          starts[-1][a]<=fad[b] and starts[-1][b]<=reserve, "long reservation")

    # E = 2L - g. One full a band, then pieces meeting from both sides.
    i=(-pow(h,-1,m))%m
    j=(L-g-i*a)//b
    check(0<=i<m and 0<=j<h and i*a+j*b==L-g,"early decomposition")
    for tick in range(n):
        last=tick+1==n
        t=dt*tick
        def active(sign):
            return {homes[sign][q] for l,r,d,q in code[sign] if l<=tick<r}
        R,F=active(1),active(-1)
        # First the common reserve. At the interface it leaves late.
        for z in range(s.h):
            q=len(pre)
            pre.append(Job((t,2),(t+dt,2 if last else 0),b,"spare",0,z,-3))
            for sign in (-1,1):
                homes[sign][q]=reserve+z*b
                keep[sign].add(q)
        ids={a:[],b:[]}
        early={a:[],b:[]}
        for d,hi,num,bound in [(a,rad[b],m+i,fad[b]),(b,fad[a],j,reserve)]:
            places=(*range(rad[d],hi,d),*range(fad[d],bound,d))
            for z,pos in enumerate(places):
                if pos in R:continue
                release=(last and z<num)
                q=len(pre)
                end=0 if release else 3 if last else 1
                pre.append(Job((t,1),(t+dt,end),d,"early" if release else "fill",0,z,-3))
                for sign in (-1,1):keep[sign].add(q)
                homes[1][q]=pos
                (early if release else ids)[d].append(q)
        if last:
            check(len(early[a])==m+i and len(early[b])==j,"R prefix")
            for z,q in enumerate(early[a]):homes[-1][q]=z*a
            for z,q in enumerate(early[b]):homes[-1][q]=2*L-(z+1)*b
        # Complete both pure reservations for F. Put all remaining a pieces
        # at the low end of the untouched bands and b pieces at their high end.
        for d,hi in [(a,fad[b]),(b,reserve)]:
            for pos in range(fad[d],hi,d):
                if pos not in F:
                    check(ids[d],"inadequate fillers")
                    homes[-1][ids[d].pop()]=pos
        lo=2*L if last else 0
        hi=fad[a]
        for q in ids[a]:
            homes[-1][q]=lo
            lo+=a
        for q in ids[b]:
            hi-=b
            homes[-1][q]=hi
        check(hi-lo==P.slack[tick]*g-(g if last else 0)>=0,"F reservation")
    check(len(pre)==len(homes[1])==len(homes[-1]),"addresses")
    return pre,keep,homes,n*dt

@dataclass
class Model(Strip):
    Q: Pre
    v: int
    triples: tuple
    keep: dict
    homes: dict
    body: Strip
    tail_ids: dict
    seam: int

    @property
    def scale(self):
        return self.s.a*self.s.b

    def bonus(self,j):
        return self.scale*self.s.cost(j.d)//j.d-(j.end[0]-j.start[0])

    @property
    def target(self):
        price=self.T*self.capacity+sum(self.bonus(j)*j.d for j in self.jobs)
        check(price%self.scale==0,"bad total")
        return price//self.scale

    def schedule(self,x):
        bit=-1 if x is None else 1
        u=assign(self.F,self.v,self.triples,x)
        inner,pos,paid=self.body.schedule(u)
        check(paid==0,"inner loss")
        keep=self.keep[bit].copy()
        home=[]
        s=self.s
        for i,j in enumerate(self.jobs):
            if j.test==-3:
                home.append(self.homes[bit][i])
            elif j.test==-1 and j.column<=2:
                first=1+u[0]
                w=(first if j.column==1 else 3-first)*s.h
                org=0 if j.column==1 else first*s.L
                if j.copy<w:
                    keep.add(i)
                    org+=j.copy*j.d
                home.append(org)
            else:
                k=self.tail_ids[i]
                if k in inner:keep.add(i)
                home.append(pos[k])
        return keep,home,(self.Q.P.delta if bit<0 else 0)

    def lp(self,forced=False):
        s=self.s
        inner=self.body.lp()[0]
        primal=[]
        for i,j in enumerate(self.jobs):
            if j.test==-3:
                v=j.d*int(i in self.keep[1])
            elif j.test==-1 and j.column<=2:
                w=s.L+s.a if j.column==1 else 2*s.L-s.a
                v=min(j.d,max(0,w-j.d*j.copy))
            else:
                v=inner[self.tail_ids[i]]
            primal.append(v)
        ts=self.times()
        u=[0]*len(ts)
        y=[self.bonus(j) for j in self.jobs]
        for t,(cur,nxt) in enumerate(zip(ts,ts[1:])):
            d=nxt[0][0]-cur[0][0]
            u[t+int(forced)]=d
            if d and forced:
                j=nxt[-1]
                check(nxt[1]==0 and primal[j]==self.jobs[j].d,"bad dual transfer")
                y[j]+=d
        return primal,u,y,self.scale


def construct(v,triples,s=Spec()):
    Q=design(s)
    F=unlock(v,triples,Q.pad)
    return assemble(v,triples,s,Q,F,*prefix(Q,F.bands))


def assemble(v,triples,s,Q,F,J,keep,homes,U):
    """Append the formula part after the split last release of the prefix."""
    body=build(F,s)
    ids={}
    for k,j in enumerate(body.jobs):
        if j.test==-1:
            c=j.column
            J.append(replace(j,start=(U,1 if c==1 else c+2),end=(U+s.y,c)))
            if c==2 and j.copy+1==s.h:
                for i in range(s.h,2*s.h):
                    J.append(Job((U,4),(U+s.y,2),s.b,"big",2,i,-1))
            if c>2:ids[len(J)-1]=k
        else:
            ids[len(J)]=k
            J.append(replace(j,start=(U+j.start[0],j.start[1]),end=(U+j.end[0],j.end[1])))
    return Model(F,s,J,U+body.T,Q,v,tuple(triples),keep,homes,body,ids,U)
