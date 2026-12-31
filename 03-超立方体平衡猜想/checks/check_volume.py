"""Check the identities in tails §§4, 8 and 9 on finite cubes.

The comparisons use integer weights or exact fractions. The arbitrary
laws used for telescoping need not be product laws or invariant under flips.
"""
from fractions import Fraction as F
from math import comb
from itertools import permutations

def neighbors(d):
    return [sum(1 << (v ^ (1<<i)) for i in range(d)) for v in range(1<<d)]

def bits(mask):
    while mask:
        b=mask & -mask
        yield b.bit_length()-1
        mask-=b

def subsets(mask):
    x=mask
    while True:
        yield x
        if not x:
            break
        x=(x-1)&mask

def test_exchange(d):
    nbr=neighbors(d)
    universe=(1<<(1<<d))-1
    union=[0]*(universe+1)
    for mask in range(1,universe+1):
        b=mask & -mask
        union[mask]=union[mask-b]|nbr[b.bit_length()-1]
    ind=[a for a in range(universe+1) if a & union[a]==0]
    count=changed=0
    for face in range(universe+1):
        seen=set()
        for a in ind:
            for b in ind:
                moved=(a^b)&face
                first,second=a^moved,b^moved
                R=union[first & ~face]&face
                S=union[second & ~face]&face
                u,v=first&R,second&S
                first^=u
                second^=v
                assert first & union[first]==second & union[second]==0
                assert u & ~R == v & ~S == 0
                key=(first,second,u,v)
                assert key not in seen
                seen.add(key)
                restored=(first^second^u^v)&face
                assert (first^u^restored,second^v^restored)==(a,b)
                assert a.bit_count()+b.bit_count()==sum(i.bit_count() for i in key)
                count+=1
                changed+=bool(u or v)
    return count,changed

def test_telescoping(d):
    nbr=neighbors(d)
    U=[v for v in range(1<<d) if v.bit_count()%2==0]
    Omask=sum(1<<v for v in range(1<<d) if v not in U)
    Umask=sum(1<<v for v in U)
    def available(w):
        return sum(1<<v for v in U if not (nbr[v]&w))
    tests=0
    for w in subsets(Omask):
        mask=available(w)
        q={v:F(2,7) if mask>>v&1 else F(0) for v in U}
        W={x:1+(x*x+5*w+7*x)%23 for x in subsets(mask)}
        total=sum(W.values())
        exact=sum(m*sum(not(nbr[y]&x) for y in bits(Omask)) for x,m in W.items())
        prod=F(0)
        for y in bits(Omask):
            prod+=F(5,7)**(nbr[y]&mask).bit_count()
        for order in permutations(U):
            old=0
            correction=F(0)
            for v in order:
                b=1<<v
                later=Umask & ~(old|b)
                for past in subsets(old&mask):
                    sub={x:m for x,m in W.items() if x&old==past}
                    mass=sum(sub.values())
                    predicted=F(sum(m for x,m in sub.items() if x&b),mass)
                    C=sum(F(5,7)**(nbr[y]&mask&later).bit_count()
                          for y in bits(nbr[v]) if not (nbr[y]&past))
                    correction+=mass*(predicted-q[v])*C
                old|=b
            assert exact==total*prod-correction
            tests+=1
    return tests

def test_caps():
    count=0
    for m in range(1,65):
        for a,b in [(1,9),(1,2),(3,5),(4,1)]:
            W=[comb(m,k)*a**k*b**(m-k) for k in range(m+1)]
            total=(a+b)**m
            assert sum(W)==total
            lower=0
            for k in range(m):
                lower+=W[k]
                if W[k]>=W[k+1]:
                    assert total-lower <= m*W[k]
                else:
                    assert lower <= (k+1)*W[k]
                count+=1
    return count

if __name__=="__main__":
    for d in (1,2,3):
        total,changed=test_exchange(d)
        print(f"Q{d}: {total} set pairs and exchange regions, {changed} requiring repairs.")
    print("Conditional telescoping identities:",sum(test_telescoping(d) for d in (1,2,3)))
    print("Binomial cap comparisons:",test_caps())
    print("PASS: exact two-sample restorations, conditional identities and cap comparisons.")
