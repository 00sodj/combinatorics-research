"""Exact checks of the translated covariance inequality and two limitations.
Standard library only. An upset is represented by its entire truth table.
"""
from functools import cache
from random import Random

@cache
def upsets(n):
    if n==0:
        return ((0,),(1,))
    old=upsets(n-1)
    return tuple(a+b for a in old for b in old if all(u<=v for u,v in zip(a,b)))

def hadamard(a):
    v=list(a)
    d=1
    while d<len(a):
        for u in range(0,len(a),2*d):
            for i in range(u,u+d):
                x,y=v[i],v[d+i]
                v[i],v[d+i]=x+y,x-y
        d*=2
    return v

def variations(g):
    m=len(g)
    return [sum(abs(y-g[j^i]) for j,y in enumerate(g)) for i in range(m)]

def check(a,g,spec,var):
    N=len(a)
    # LHS and RHS both multiplied by N^3.
    cov=N*(N*sum(x*y for x,y in zip(a,g))-sum(a)*sum(g))
    c=[v*x*x for v,x in zip(var,spec)]
    tot=sum(c)
    for val in hadamard(c):
        assert 2*cov>=tot-val
    return N

def all_small(n):
    fam=upsets(n)
    spect=[hadamard(a) for a in fam]
    tests=[variations(g) for g in fam]
    cnt=sum(check(a,g,s,v) for a,s in zip(fam,spect) for g,v in zip(fam,tests))
    print(f"n={n}: {len(fam)} upsets, {cnt:,} triples",flush=True)

def rule(n,minima):
    return tuple(int(any(all(x>>(i-1)&1 for i in S) for S in minima))
                 for x in range(1<<n))

def layers():
    # A threshold-dependent flip cannot simply replace a fixed flip.
    n=5
    a=rule(n,[(1,2,3),(1,3,4),(1,2,5)])
    g=rule(n,[(2,4),(3,5),(4,5)])
    N=len(a)
    assert all(not (a[j] and a[N-1-j]) for j in range(N))
    c=variations(g)
    check(a,g,hadamard(a),c)
    # Influence is stored multiplied by N. Form the integral over
    # the nested positive-level sets of those influences.
    h=[c[1<<i] for i in range(n)]
    assert h==[0,8,8,16,16]
    diff=0
    for r in range(1,max(h)+1):
        T=sum(1<<i for i,w in enumerate(h) if w>=r)
        diff+=sum(abs(a[j]-a[j^T]) for j in range(N))
    lhs=N*sum(x*y for x,y in zip(a,g))-sum(a)*sum(g)
    assert 128*lhs==4*N*N and 128*diff==5*4*N*N and 4*lhs<diff
    print("Nested flips: true covariance 4/128, proposed lower bound 5/128.")

def useful():
    n=2
    a=rule(n,[(1,2)])
    g=rule(n,[(1,)])
    c=variations(g)
    check(a,g,hadamard(a),c)
    def rhs(T):
        return sum(x*x*v for j,(x,v) in enumerate(zip(hadamard(a),c)) if (j&T).bit_count()%2)
    assert (rhs(1),rhs(3))==(8,4)
    print("AND on two bits: flipping the first bit doubles the all-bit lower bound.")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for n in range(1,5):
        all_small(n)
    rng=Random(20261230)
    pool=upsets(5)
    for j in range(500):
        a=rng.choice(pool)
        g=[sum(v) for v in zip(*(rng.choice(pool) for _ in range(4)))]
        check(a,g,hadamard(a),variations(g))
    print("n=5: 500 pairs with integer-valued tests, all 32 flips.")
    useful()
    layers()
    print("PASS. The finite tests supplement the general proof.")
