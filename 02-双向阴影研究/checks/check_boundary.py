"""Independent exact checks of the classification for arbitrary deletion flows.

Check all ordered depths for ranks 3 through 10, including endpoint-only
counterexamples. No imports from the common-flow verification programs.
"""
from math import comb
from collections import Counter
from functools import cache
from itertools import combinations

@cache
def distribution(m,k,h):
    assert k+h<m
    n=2*m
    H=[0]*(1<<m)
    for chosen in combinations(range(n),m-k+h):
        at=set(chosen)
        z=2*k
        word=0
        for t in range(n):
            z+=1 if t in at else -1
            if t%2==0 and z>0:
                word|=1<<(t//2)
        assert z==2*h
        H[word]+=1
    assert sum(H)==comb(n,m-k+h)
    return H

def cat(a):
    return comb(2*a,a)//(a+1)

def accepted(x,j,U):
    return int(((x&j)!=0 and x!=j) or x==(U^j))

def chain(x,j,U):
    # j is the distinguished one-bit mask. If an earlier mark is
    # positive, preserve its last occurrence and the distinguished mark.
    front=x&(j-1)
    if x==(U^j):
        yield x,1
        x^=1
    elif x&j and x!=j:
        if front:
            a=1<<(front.bit_length()-1)
            while x!=(j|a):
                choices=[1<<b for b in range(U.bit_length()) if (x>>b)&1
                         and 1<<b not in (j,a) and ((x&(1<<(b-1))==0 if b else True)
                         or not x&(1<<(b+1)))]
                assert choices
                bit=choices[0]
                yield x,bit
                x^=bit
            yield x,a
            x^=a
        else:
            yield x,j
            x^=j
    while x:
        yield x,x&-x
        x^=x&-x

def example(m,k):
    U=(1<<m)-1
    base=distribution(m,0,0)
    N=sum(base)
    j=1<<k
    f=[accepted(x,j,U) for x in range(U+1)]
    assert all(f[x]+f[x^U]==1 for x in range(U+1))
    for x in range(U+1):
        assert all(f[x]<=f[x|(1<<u)] for u in range(m))
    q=Counter()
    for x,n in enumerate(base):
        s=x
        for old,a in chain(x,j,U):
            assert old==s and s&a and a.bit_count()==1
            assert not (s&(a>>1) and s&(a<<1))
            q[s,a]+=2*n
            s^=a
        assert s==0
    balance=Counter()
    coeff=[0]*m
    load=[0]*m
    for (s,a),amount in q.items():
        balance[s]+=amount
        balance[s^a]-=amount
        coeff[a.bit_length()-1]+=amount*(f[s]-f[s^a])
        load[a.bit_length()-1]+=amount
    assert all(balance[s]==2*base[s] for s in range(1,U+1))
    assert sum(coeff)==N and load==[N]*m
    assert sum(coeff[k+1:])==0
    assert coeff[k]==cat(k)*comb(2*(m-k),m-k)-2*cat(k)*cat(m-1-k)
    count=0
    for h in range(min(k,m-k-2)+1):
        law=distribution(m,k,h)
        W=sum(law)
        g=[sum(v for s,v in enumerate(law) if s>>a&1) for a in range(m)]
        true=sum(f[s]*t for s,t in enumerate(law))
        b=m-k-1
        miss=comb(2*b+1,b-h)
        assert W-g[k]==miss
        assert (W-true)*(2*b+1)==2*(b-h)*miss
        assert sum(x*y for x,y in zip(coeff,g))>N*true
        count+=1+(k!=h)
    return count

if __name__=='__main__':
    if not __debug__:
        raise ValueError("Enable assertions.")
    pairs=0
    for m in range(3,11):
        n=sum(example(m,k) for k in range(1,m-1))
        assert n==m*(m-1)//2-1
        for k in range(m):
            h=m-1-k
            law=distribution(m,k,h)
            assert law[-1]+1==sum(law)
            assert law[((1<<m)-1)^(1<<k)]==1
        print(f"m={m}: {n} interior depths (including reflection), all terminal depths.")
        distribution.cache_clear()
        pairs+=n
    # Closed-form sign margins.
    for m in range(2,321):
        C=comb(2*m,m)
        for k in range(m):
            h=m-1-k
            L=comb(2*m,2*h+1)*cat(k)*cat(h)
            assert L*(2*k+1)*(2*h+1)==C*comb(m,k)*comb(m,h)
            assert 2*L>C
            if 1<=k<m-1:
                assert 3*(k+1)*cat(k)*comb(2*(m-k),m-k)<=2*C
                r=min(k,m-k-2)
                assert 3*(k+1)*(m-k-1-r)>2*(m-k-1)+1
    print(f"PASS. {pairs} interior comparisons by enumeration, bounds through m=320.")
