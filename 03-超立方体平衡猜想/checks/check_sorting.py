"""Finite tests of the sequential coupling, sorting, availability and erasure.

All distributions, couplings and combinatorial identities use Fraction.
Logarithmic inequalities below are floating-point diagnostics only.
The exact general entropy arguments are in the papers and Lean sources.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations
from math import log, log1p, fsum

EVEN = [0,3,5,6]
ODD = [1,2,4,7]
E = sum(1 << i for i in EVEN)
O = 255 ^ E
NB = [sum(1 << (v ^ (1 << k)) for k in range(3)) for v in range(8)]
SETS = [x for x in range(256) if all(not x >> v & 1 or not x & NB[v] for v in range(8))]
assert len(SETS) == 35


def push(dist, fn):
    out = defaultdict(F)
    for x,m in dist.items():
        out[fn(x)] += m
    return dict(out)


def flip(x, k):
    return sum(1 << (v ^ (1 << k)) for v in range(8) if x >> v & 1)


def conditional(law, mask, bit):
    den = push(law, lambda x: x & mask)
    num = push(law, lambda x: x & (mask|bit))
    return {s: num.get(s|bit,0) / w for s,w in den.items()}


def coupled(left, right, order):
    joint = {(0,0):F(1)}
    mask = 0
    for v in order:
        bit = 1 << v
        assert not bit & mask
        ca = conditional(left,mask,bit)
        cb = conditional(right,mask,bit)
        new = defaultdict(F)
        for (x,y),mass in joint.items():
            a,b = ca[x],cb[y]
            for i,j,f in [(0,0,1-max(a,b)),(1,1,min(a,b)),(1,0,max(0,a-b)),(0,1,max(0,b-a))]:
                if f:
                    new[x | i*bit, y | j*bit] += mass*f
        joint = new
        mask |= bit
    assert push(joint,lambda z:z[0]) == left and push(joint,lambda z:z[1]) == right
    return joint


def avg(law,fn):
    return sum(w * fn(x) for x,w in law.items())


def entropy(law):
    return -fsum(float(q)*log(q) for q in law.values())


def free(law,lam):
    return entropy(law)+float(avg(law,int.bit_count))*log(lam)


def available(y,x):
    return int(not NB[y] & x)


def full_test(law,second,order,lam):
    joint = coupled(law,second,order)
    first = push(joint, lambda z: (z[0]&z[1]&E) | ((z[0]|z[1])&O))
    other = push(joint, lambda z: (z[0]&z[1]&O) | ((z[0]|z[1])&E))
    assert set(first).union(other).issubset(SETS)
    assert sum(avg(a,int.bit_count) for a in [law,second]) == sum(avg(a,int.bit_count) for a in [first,other])
    assert free(first,lam)+free(other,lam)+1e-11 >= free(law,lam)+free(second,lam)


def partial_test(law,second,order,lam,logZ):
    a,b = (push(dist,lambda z:z&E) for dist in (law,second))
    joint = coupled(a,b,order)
    meet = push(joint,lambda z:z[0]&z[1])
    join = push(joint,lambda z:z[0]|z[1])
    assert entropy(meet)+entropy(join)+1e-11 >= entropy(a)+entropy(b)
    gain = 0
    for y in ODD:
        def inc(z):
            x,t = z
            delta = available(y,x&t)+available(y,x|t)-available(y,x)-available(y,t)
            assert delta == int(bool(x & NB[y]) and bool(t & NB[y]) and not x&t&NB[y])
            return delta
        gain += avg(joint,inc)
    assert log1p(lam)*float(gain) <= 2*logZ-free(law,lam)-free(second,lam)+1e-11
    return gain


def run():
    one = full = clear = 0
    nonzero = 0
    for k,lam in enumerate([F(1,5),F(1),F(7,3)]):
        raw = {x: lam**x.bit_count() * (1+(x*11+k)%7) for x in SETS if (x+k)%4 != 0}
        z = sum(raw.values())
        law = {x:q/z for x,q in raw.items()}
        second = push(law,lambda z:flip(z,k))
        logZ = log(sum(lam**x.bit_count() for x in SETS))
        for order in permutations(EVEN):
            nonzero += partial_test(law,second,order,lam,logZ) > 0
            one += 1
        for order in [list(range(8)),list(range(7,-1,-1)),EVEN+ODD,ODD+EVEN,[5,0,4,3,1,2,7,6]]:
            full_test(law,second,order,lam)
            full += 1
        for mask in SETS:  # includes independent subsets meeting both parities
            cleared = push(law,lambda z:z & ~mask)
            price = avg(law,lambda z:sum(available(v,z) for v in range(8) if (mask>>v)&1))
            assert free(law,lam)-free(cleared,lam) <= log1p(lam)*float(price)+1e-11
            clear += 1
    assert nonzero > 0
    print('Couplings:',one,'one-parity including',nonzero,'with positive gain,',full,'full;',clear,'erasures.')
    print('PASS: rational marginal, size, support and availability checks. Log comparisons use float tolerance 1e-11.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Do not use -O')
    run()
