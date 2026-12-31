"""Finite stress tests for index conventions in spider-all.tex.

Runs on every partition through order 30 and on a structured set of trees
at the short/long arm transition. Supplemental, not part of the proof.
"""
from collections import Counter
from itertools import accumulate
from fractions import Fraction as R


def verify(condition,*args):
    if not condition:
        raise ArithmeticError(args)


def partitions(k, top):
    if k == 0:
        yield ()
        return
    for q in range(min(k,top),0,-1):
        for p in partitions(k-q,q):
            yield (q,)+p


def test(n,parts):
    # Parts are positive entries of d_i-1, vertex labels begin at 1.
    child=[0]+list(parts)+[0]*(n-len(parts))
    child[1]+=1
    parent=[0,0]+[i for i,count in enumerate(child) for _ in range(count)]
    verify(len(parent)==n+1)
    depth=[0,0]
    for i in range(2,n+1):
        depth.append(depth[parent[i]]+1)
    count=Counter(depth[1:])
    m=n-len(parts)
    N=n-1
    h,r=divmod(N,m)
    k=max(i for i in range(1,n+1) if child[i]>=2)
    q=k-1
    g=depth[k] if q else 1
    L=sum(count[i] for i in range(1,g+1))
    B=m*g-L
    masks=[1<<(i-1) for i in range(1,n+1)]
    masks.insert(0,0)
    leafmask=((1<<m)-1)<<(n-m)
    for v in range(n,1,-1):
        masks[parent[v]]|=masks[v]
    sizes=[x.bit_count() for x in masks]
    s=[(x&leafmask).bit_count()-1 for x in masks]
    verify(sizes[1]==n and sizes[2]*2<=n)
    verify(all(x>=y for x,y in zip(sizes[1:],sizes[2:])))
    verify(sum(s[2:k+1])==B and B>=0)
    if q:
        verify(m>=3*2**(g-1)+1 and q<=m-child[1])
    verify(set(depth[n-m+1:]) <= {(N+B)//m,(N+B+m-1)//m})
    for d in range(1,g):
        verify(2*count[d]<=count[d+1])
    for i in range(g+1,max(depth)):
        verify(count[i]==m)
    for i in range(2,n+1):
        b=(n-i)//m+1
        if i>k:
            verify(sizes[i]==b and s[i]==0)
            verify(parent[i+m]==i if i+m<=n else child[i]==0)
        else:
            verify(h<=b<=h+1)
            verify((h-1)*s[i]<=sizes[i]-b)
            verify(sizes[i]<=s[i]+(s[i]+1)*(h+1))
    # Chain offsets by actual child counts.
    starts=[0]*child[1]+[depth[i] for i in range(2,k+1) for _ in range(child[i]-1)]
    verify(len(starts)==m and sum(starts)==B)
    v=m*sum(j*j for j in starts)-B*B
    verify(4*v<=9*m*m)
    spider_depth=sum((i+m-1)//m for i in range(1,n))
    delta=sum(depth)-spider_depth
    t=(N+B)%m
    verify(2*m*delta==2*N*B+t*(m-t)-r*(m-r)-v)
    verify(0<=m*delta<=n*B)
    # Integer prefix majorization, conditional level means and slopes.
    rows=[0,sum(depth)]
    for i in range(2,n+1):
        rows.append(rows[parent[i]]+n-2*sizes[i])
    verify(rows[1:]==sorted(rows[1:]))
    total=sum(rows)
    prefixes=list(accumulate(rows))
    for i in range(1,n):
        verify(2*n*n*prefixes[i]>i*(n+i)*total)
    means=Counter()
    for i in range(1,n+1):
        means[depth[i]]+=rows[i]-rows[1]
    for e in {(N-L)//m,(N-L-1)//m}:
        if e<0 or not e*m<=N-L<=(e+1)*m:
            continue
        ell=g+e
        for j in range(max(depth)):
            x=means[j+1]*count[j]-means[j]*count[j+1]
            verify(0<=x<=count[j]*count[j+1]*(n-2*(ell-j)))
    if g>=2:
        verify(count[g]*((1<<g)-1)>=L*(1<<(g-1)))
        verify(count[g]>=L+m-N)
        if N<=2*m and g in (2,3):
            t=min(4,count[g]//count[g-1])
            C=2-R(1,1<<(g-2))
            verify(count[g]*(t+C)>=t*L)
            if t<4:
                verify(count[g]*t>=m+(t-1)*(L+m-N))
    # For each truncation, independently reconstruct the new depths.
    Bj=0
    for j in range(k,1,-1):
        Bj+=s[j]
        phase=Bj%m
        cumulative=0
        truncated=[0]*(n+1)
        for i in range(j,n+1):
            truncated[i]=1+truncated[parent[i]]
            a=i-j+1
            ds=(a+m-1)//m
            zstar=(a+Bj+m-1)//m-ds
            z=truncated[i]-ds
            verify(0<=z<=zstar and (i<=k or zstar==z),n,parts,j,i,z,zstar)
            cumulative+=m*zstar-Bj
            verify(-phase*(m-phase)<=cumulative<=0)
    return q


def stress():
    seen=cuts=0
    for n in range(3,31):
        for part in partitions(n-2,n-2):
            seen+=1
            cuts+=test(n,part)
    print("Through order 30",seen,"trees,",cuts,"cutoffs",flush=True)
    seen=cuts=0
    for m in (4,7,8,13,19,20,25,30,40,52,68,80):
        cores={(m-3,1),(1,)*(m-2)}
        for b in (2,3,4,6,11):
            u,v=divmod(m-2,b)
            cores.add((b,)*u+((v,) if v else ()))
        for core in cores:
            q=len(core)-1
            for h in (1,2,10,11,12):
                for r in {0,max(0,q-1),q,min(m-1,q+1),m-1}:
                    N=m*h+r
                    unary=N-m-q
                    if unary<0:
                        continue
                    seen+=1
                    cuts+=test(N+1,tuple(v+1 for v in core)+(1,)*unary)
    print("Structured tests",seen,"trees,",cuts,"cutoffs",flush=True)


if __name__=="__main__":
    stress()
