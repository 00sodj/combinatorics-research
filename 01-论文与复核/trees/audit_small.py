"""Independent small-order audit using iterated descendant intervals.

Number vertices 1,...,n.  Write C_i = 1 + number of children of the
first i vertices.  Then n-i+P(C_i)=P(i), P(n)=0 is the sum of deficits
of iterated prefix endpoints.  Each subtree size equals P(i-1)-P(i).
"""
from audit_unique import check, ratios
from fractions import Fraction as R
from itertools import accumulate
from functools import lru_cache
from math import isqrt

def criterion(n,Cmin,Cmax):
    # Negative prefix potentials are bounded by iteration, independently
    # of the child-by-child comparisons in the principal certificate.
    k=len(Cmin)-1
    A=[0]*(n+1)
    B=[0]*(n+1)
    for j in range(n,k,-1):
        A[j]=B[j]=n-j
    for j in range(k,0,-1):
        A[j]=n-j+A[Cmax[j]]
        B[j]=n-j+B[Cmin[j]]
    lower=[1]*(n+1)
    upper=[1]*(n+1)
    U=(n-k)*(n-1)
    for i in range(k,1,-1):
        lower[i]=max(lower[i+1],A[i-1]-B[i])
        a=A[i-1]-A[i]
        U+=a*(n-a)
    U*=2
    upper[1]=n//2
    for i in range(2,k+1):
        upper[i]=min(upper[i-1],B[i-1]-A[i])
    l=[0]*(n+1)
    h=[0]*(n+1)
    total=squares=S=0
    j=u=1
    for i in range(2,n+1):
        while Cmin[j]<i:j+=1
        while Cmax[u]<i:u+=1
        lo=l[i]=max(l[i-1],l[u]+n-2*upper[i])
        hi=h[i]=h[j]+n-2*lower[i]
        # Pairwise difference between any later and earlier row sums.
        S+=(i-1)*hi*hi-2*hi*total+squares
        total+=lo
        squares+=lo*lo
    return S,U*U


def direct(n,C,bound):
    # Root path of each vertex encoded as a bit set. Distance is
    # the size of the symmetric difference of the two path sets.
    paths=[0]
    for i in range(1,len(C)):
        for j in range(C[i-1],C[i]):
            paths.append(paths[i-1]|(1<<j))
    check(len(paths)==n)
    d=[[(a^b).bit_count() for a in paths] for b in paths]
    x=[1]*n
    for i in range(21):
        y=[sum(a*b for a,b in zip(row,x)) for row in d]
        if not i:U=sum(y)
        x,previous=y,x
    check(all(n*b*bound.denominator<U*a*bound.numerator for a,b in zip(previous,x)),n,C)


def count(n,limit=2000000):
    spider={m:ratios(n,m,30) for m in range(2,n)}
    m=max(spider,key=lambda x:spider[x][0])
    check(all(k==m or spider[k][1]<spider[m][0] for k in spider))
    cut=min(R(50,47),spider[m][0])
    target=cut*(cut-1)
    num,den=target.numerator,target.denominator
    visited=refined=covered=0
    @lru_cache(None)
    def complete(h,s,cap):
        if h==0:return int(s==0)
        a=(s+h-1)//h
        return sum(complete(h-1,s-x,x) for x in range(a,min(cap,s-h+1)+1))
    def process(prefix,h,s,cap):
        nonlocal visited,refined,covered
        visited+=1
        if visited>limit:raise ArithmeticError("budget",n,visited)
        Cmin=list(prefix)
        Cmax=list(prefix)
        if h:
            a,r=divmod(s,h)
            z=prefix[-1]
            for i in range(1,h+1):
                Cmin.append(z+i*a+min(i,r))
                Cmax.append(z+min(i*cap,s-(h-i)))
        p,q=criterion(n,Cmin,Cmax)
        if p*den<q*num:
            covered+=complete(h,s,cap)
            return
        if Cmin==Cmax:
            covered+=1
            refined+=1
            direct(n,Cmin,cut)
            return
        for x in range(min(s-h+1,cap),(s+h-1)//h-1,-1):
            process(prefix+(prefix[-1]+x,),h-1,s-x,x)
    # All branches contain at least one nonroot branching vertex.
    # Root has D children, k vertices are internal.  Exclude D=n-k.
    for k in range(2,n-1):
        for D in range(1+(n-2+k-1)//k,n-k):
            process((1,1+D),k-1,n-1-D,D-1)
    partitions=[1]+[0]*(n-2)
    for i in range(1,n-1):
        for j in range(i,n-1):
            partitions[j]+=partitions[j-i]
    check(covered+n-2==partitions[-1],n,covered,partitions[-1])
    print(n,m,visited,refined,covered,flush=True)
    return visited,refined,covered

if __name__=='__main__':
    from sys import argv
    orders=list(map(int,argv[1:])) or range(3,126)
    results=[count(n) for n in orders]
    print("Totals",*[sum(a) for a in zip(*results)])
