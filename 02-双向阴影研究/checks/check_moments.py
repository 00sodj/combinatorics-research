"""Second, independent replay of the higher-rank identities.

The only inputs are gzip-compressed certificates. This checker uses ballot
numbers for path counts. It tests the nonconstant squarefree monomials and
counts all uniform generator coefficients by a closed formula.
"""
import gzip
import json
from math import comb
from pathlib import Path
import sys

def ballot(a,k):
    if a<k:
        return 0
    return (2*k+1)*comb(2*a,a-k)//(a+k+1)

def walks(m,k,h,x):
    if x==(1<<m)-1:
        return comb(2*m,m-k+h)-(comb(2*m,m-k-h-1) if k+h<m else 0)
    if x&((1<<k)-1)!=(1<<k)-1 or (x>>(m-h))!=(1<<h)-1:
        return 0
    pattern=f'{x:0{m}b}'[::-1]
    l=len(pattern)-len(pattern.lstrip('1'))
    r=len(pattern)-len(pattern.rstrip('1'))
    z=ballot(l,k)*ballot(r,h)
    runs=pattern[l:m-r].replace('01','0 1').replace('10','1 0')
    for piece in runs.split():
        z*=ballot(len(piece),0)
    return z

def moments(arr):
    a=arr[:]
    d=1
    while d<len(a):
        for i in range(0,len(a),2*d):
            for j in range(i,i+d):
                a[j]+=a[j+d]
        d*=2
    return a

def tests(m,k,h):
    z=moments([walks(m,k,h,x) for x in range(1<<m)])
    assert z[0]==comb(2*m,m-k+h)
    return z

def crossing(m,T,F):
    t=T.bit_count()
    a=(T&F).bit_count()
    r=(F&~T).bit_count()
    allsplit=(1<<(t-1))-1
    # First cover every forced point. If a forced point is missed,
    # allow all the covered forced points to choose only one side.
    # When no forced point is chosen, compensate for double-counting.
    return 3**(m-t-r)*(allsplit*(1<<r)
          +((1<<(t-a))-1-(a==0))*((1<<r)-1)-(a==0)*allsplit)

def audit(m):
    folder=Path(__file__).resolve().parent
    if m>=14:
        def read_data():
            with gzip.open(folder/f"extended-m{m}.jsonl.gz","rt",encoding="ascii") as src:
                for row in src:
                    yield json.loads(row)
        records=read_data()
        rank,d,edges=next(records)
    else:
        with gzip.open(folder/f"extended-m{m}.json.gz","rt",encoding="ascii") as src:
            rank,d,edges,records=json.load(src)
    asserted=0
    n=1<<m
    assert rank==m and type(d) is int and d>0
    idx=[[i for i in range(m) if t&(1<<i)] for t in range(n)]
    rho=[sum(1<<(m-1-i) for i in row) for row in idx]
    flow=[[0]*n for j in range(m)]
    for x,i,w in edges:
        assert type(w) is int and w>0 and 0<x<n and i in idx[x] and not flow[i][x]
        flow[i][x]=w
    for row,x in enumerate(flow):
        assert sum(x)==d
        assert all(x[s]==flow[m-1-row][rho[s]] for s in range(n))
    q=[moments(z) for z in flow]
    base=tests(m,0,0)
    for t in range(1,n):
        assert sum(q[i][t] for i in idx[t])*base[0]==2*d*base[t]
    need={(k,h) for k in range(m+1) for h in range(m+1) if 0<k+h<m}
    for k,h,b,exc in records:
        assert type(b) is int and b>0 and k>=h
        for u,v in {(k,h),(h,k)}:
            need.remove((u,v))
            F=sum(1<<j for j in range(m) if j<u or j>=m-v)
            bias=[0]*n
            visited=set()
            for x,y,w in exc:
                assert 0<x<y<n and x&y==0 and type(w) is int and w>0 and w!=b
                assert (x,y) not in visited
                visited.add((x,y))
                if u!=k:
                    x,y=rho[x],rho[y]
                assert F&~(x|y)==0 or F&x==0 or F&y==0
                bias[x|y]+=w-b
                bias[x]-=w-b
                bias[y]-=w-b
            extra=moments(bias)
            z=tests(m,u,v)
            for t in range(1,n):
                lhs=d*z[t]-sum(z[1<<i]*q[i][t] for i in idx[t])
                assert lhs==extra[t]+b*crossing(m,t,F),(m,u,v,t)
                asserted+=1
    assert not need
    print(f"m={m}, {asserted:,} mixed moment identities by ballot counts, "
          f"plus {n-1:,} base identities.",flush=True)

if __name__=='__main__':
    if not __debug__:
        raise ValueError('This checker requires assertions.')
    for m in ([int(x) for x in sys.argv[1:]] or [10,11,12,13,14]):
        audit(m)
    print('PASS. Independent monomial replay.')
