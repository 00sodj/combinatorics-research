from fractions import Fraction as Q
from math import comb
from itertools import product

def atoms(n, b):
    return comb(n,b) if 0 <= b <= n else 0

for m in list(range(6,70)) + [1599, 1600, 1601, 1617, 2000]:
    denominator = comb(2*m,m)
    D=Q(4*comb(2*m-6,m-4)+4*comb(2*m-6,m-5)+comb(2*m-6,m-6),denominator)
    assert D==Q((m-3)*(m-1)*(9*m-20),8*(2*m-1)*(2*m-3)*(2*m-5))
    assert Q(comb(2*m-5,m-2),comb(2*m,m-1)) == Q(m*m-1,8*(2*m-1)*(2*m-3))
    if m>=20:
        assert Q(23,32)<1-2*D<Q(3,4)
    if m>=1600:
        k=m//10
        x=Q((m+k)*(m+k-1),(2*m-1)*(2*m-2))
        assert x<Q(31,100)
        assert 1-Q(m-k,2*m)*(1-x)<Q(1379,2000)
        assert 121*25<2*m-1
print('two-block identities passed for m=6..69,1599,1600,1601,1617,2000')

# Classify the two triples via forward prefix heights and backward suffix heights.
for m in [6,9,20,1600,1601]:
    polarity=0
    mixed=0
    for word in product([-1,1],repeat=6):
        x,y,z,u,v,w = word
        plus=word.count(1)
        if x>0 and x+y+z>0 and -w<0 and -w-v-u<0:
            polarity+=atoms(2*m-6,m-plus)
        if 2+x+y+z<0 and ((-w>0)!=(-w-v-u>0)):
            mixed+=atoms(2*m-6,m-1-plus)
    assert polarity==4*comb(2*m-6,m-4)+4*comb(2*m-6,m-5)+comb(2*m-6,m-6)
    assert mixed==comb(2*m-5,m-2)
print('end triple checks passed for m=6,9,20,1600,1601')

for r in range(3,501):
    d=r+(2 if r%2 else 3)
    cutoff=(d+1)//2
    gain=Q(0)
    for s in range(1,d+1):
        gain += Q(atoms(d-s,cutoff-s),2**(d-s+1))
        assert gain>=Q(min(s,r),2*r)
        assert gain>=Q(min(s,r-1),2*r)+Q(1,100*r)
    assert gain==Q(1,2)
    q=3
    while (3**q)*10**6*r**3>4**q:
        q+=2
    N=r*q+d-r
    U=10**6*(N+1)**2*4**q+1
    de,DE=Q(1,2**q),Q(3,5)**q
    assert r*(r-1)*DE**2<=de/8
    assert 40*N*de.denominator**2 < U**6
    assert r*DE<=Q(1,800*r*r)
    assert Q(r*40000,1001**(q-1)) <= de**2/4
    assert min(de**2/4,Q(1,80000*U*r*r)) > Q(80*N,U**6)
    assert Q(1,d)-2*r*DE-Q(50*N,U) >= Q(1,4*r)
    assert Q(1,256*r)>Q(8,U**32)
    assert Q(50*N,U**2) <= de/4
    assert (1-de/8-Q(40*N,U**6))*(1-Q(4,U**4))>=1-de/4
    assert U<= (r+1)**90
    assert 2**(q+1)<=(r+1)**35
print('forcing inequalities and separation constants passed for r=3..500')
