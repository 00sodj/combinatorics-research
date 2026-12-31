"""Independent finite checks for the star-transition manuscript and its solver.

Default: all 2<=R<=64, 1<=T<=40 and 2<=k<=R. Python 3.10+, standard library.
All integer decisions use exact arithmetic. This is not the general proof.
"""
from math import comb
from functools import lru_cache
import sys
from phase import (winners, score, diff, last_rank, first_depth,
                   first_extra, first_rank)
from solve import profiles


def require(test,*args):
    if not test:
        raise ArithmeticError(args)


@lru_cache(None)
def row(n):
    return [comb(n,i) for i in range(n+1)]


def all_scores(R,T):
    """Direct convolution for every level, using no adjacent difference formula."""
    V=[[0]*(R+1) for k in range(R+1)]
    for j in range(1,R+1):
        block=row(2*j-1)
        out=row(2*(R-j)+T+1)
        counts=[0]*(R+1)
        for w in range(R-j+1):
            for i in range(min(len(block),R+1-w)):
                counts[i+w]+=out[w]*block[i]
        for k in range(2,R+1):
            V[k][j]=counts[R]-counts[R-k]
    return V


def statuses(v):
    target=max(v[1:])
    return tuple(i for i in range(1,len(v)) if v[i]==target)


def status(opt):
    return -1 if 1 not in opt else (1 if opt==(1,) else 0)


def verify(limit,extra):
    seen=total=nonstar=ties=edges=0
    lastR={}
    for R in range(2,limit+1):
        lastT={}
        for T in range(1,extra+1):
            V=all_scores(R,T)
            prev=None
            depth=None
            for k in range(2,R+1):
                v=V[k]
                opt=statuses(v)
                flag=status(opt)
                require(opt==winners(R,k,T),'solver',R,k,T,opt)
                require(v[opt[0]]==score(R,k,T,opt[0]),'direct',R,k,T)
                for i in range(1,R+1):
                    inc=v[i+1]-v[i] if i<R else -v[i]
                    require(diff(R,k,T,i)==(inc>0)-(inc<0),'increment',R,T,k,i)
                    edges+=1
                if T>1:
                    require(max(opt)<=min(lastT[k]),'extra direction',R,k,T)
                    if status(lastT[k])>=0:
                        require(flag==1,'extra strict',R,k,T)
                if prev:
                    require(max(opt)<=min(prev),'depth direction',R,k,T)
                    if status(prev)>=0:
                        require(flag==1,'depth strict',R,k,T)
                if k<R and lastR[T,k]<=0:
                    require(flag==-1,'rank strict',R,k,T)
                if k>2 and lastR[T,k-1]>=0:
                    require(flag==1,'bottom strict',R,k,T)
                if flag>=0 and depth is None:
                    depth=k
                if flag>=0 and (T==1 or 1 not in lastT[k]):
                    require(first_extra(R,k)==T,'first T',R,k,T)
                lastT[k]=prev=opt
                total+=1
                seen+=R
                ties+=int(len(opt)>1)
                nonstar+=int(flag<0)
            require(depth==first_depth(R,T),'depth',R,T)
            if R>2:
                require(depth in (lastR[T,0],lastR[T,0]+1),'step',R,T)
            lastR[T,0]=depth
            for k in range(2,R+1):
                lastR[T,k]=status(lastT[k])
    print("Exact grid:",limit,extra,"triples",total,"score entries",seen,"edge signs",edges)
    print("Nonstar winners",nonstar,"ties",ties)


def exhaustive_by_recurrence(R,k,T):
    ms=[(x.size-x.counts[0],x.index) for x in profiles(2*R+T,R,1,[k]) if x.index]
    best=max(ms)[0]
    return tuple(sorted(i for s,i in ms if s==best))


def tables(quick):
    # Columns b, first R at T=1.
    bottom=[(2,4),(3,5),(4,7),(5,8),(8,12),(10,14),(15,20),(20,26),
            (25,31),(50,59),(100,113),(200,220),(500,533),(1000,1049),
            (5000,5123),(10000,10181)]
    # Columns k, last R at T=1.
    end=[(2,5),(3,10),(4,17),(5,24),(8,52),(10,75),(15,146),
         (20,234),(25,340),(50,1096),(75,2199),(100,3620),(150,7356),(200,12217)]
    print("b / first R for all T>=1 / Li-Wu r")
    for b,R in bottom:
        if quick and R>300: continue
        require(first_rank(b,1)==R,'first rank',b,R)
        require(exhaustive_by_recurrence(R,R-b,1)==(1,),'at',b,R)
        if R-b>2:
            require(1 not in exhaustive_by_recurrence(R-1,R-b-1,1),'before',b,R)
        print(b,R,R-1)
    print("k / last R for all T>=1 / winner after the transition")
    for k,R in end:
        if quick and R>300: continue
        require(last_rank(k)==R,'last rank',R,k)
        require(exhaustive_by_recurrence(R,k,1)==(1,),'at',R,k)
        ids=exhaustive_by_recurrence(R+1,k,1)
        require(1 not in ids,'after',R,k)
        print(k,R,ids)
    for T in (1,2,3,5,7,10):
        for k in (2,4,7,10,14,19):
            R=last_rank(k,T)
            require(1 in exhaustive_by_recurrence(R,k,T),'last',R,k,T)
            require(1 not in exhaustive_by_recurrence(R+1,k,T),'loss',R,k,T)
    for R,k,T,w,value in [(4,2,2,(1,),39),(4,2,3,(1,),65),
                         (6,2,1,(6,),132),(10,2,2,(9,),19448),
                         (12,2,3,(10,11),293930)]:
        require(w==winners(R,k,T) and value==score(R,k,T,w[0]),R,k,T)
    print("Examples and transition tables passed.")


if __name__=='__main__':
    quick='quick' in sys.argv[1:]
    verify(20 if quick else 64,8 if quick else 40)
    tables(quick)
    print("All finite transition checks passed.")
