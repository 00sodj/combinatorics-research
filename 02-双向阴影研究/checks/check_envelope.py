"""Exact tests for tail-envelope.tex. Standard Python 3 without -O."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb, lcm
from random import Random

if not __debug__:
    raise SystemExit("Enable assertions.")

counts = Counter()


@lru_cache(None)
def B(r):
    return comb(2*r, r)


def cat(n):
    return B(n)//(n+1)


@lru_cache(None)
def first(t, r):
    """Unnormalised prefix count for R_t = r."""
    if not t:
        return int(r == 0)
    return B(t)*B(r-t)*t//r if t <= r else 0


@lru_cache(None)
def actual_paths(n):
    rows = []
    for ups in combinations(range(1,2*n+1), n):
        z = w = prev = 0
        for s in range(1, 2*n+1):
            z += 1 if s in ups else -1
            if s < 2*n and z == 0:
                prev = s//2
            if s%2 and z > 0:
                w |= 1 << (s//2)
        rows.append((w,prev))
    return rows


def real_counts(p,q,kind):
    """Nested sign events. Test the final-excursion identity by direct enumeration."""
    def event(w,r):
        if kind == 0:
            return w.bit_count() <= 2
        if kind == 1:
            return w & ((1<<p)-1) != 0 and (w >> p) == 0
        if kind == 2:
            return ((w ^ (w >> 1)) & ((1<<(r-1))-1)).bit_count() <= 2
        return w.bit_count() <= 3 and r-w.bit_count() <= 3
    K = {}
    for r in range(p,q):
        total = 0
        for t in range(1,r+1):
            u = t-1
            signs = [0, (1<<r)-(1<<u)]
            K[u,r] = sum(event(w | tail,r) for w,prev in actual_paths(u)
                         for tail in signs)
            total += K[u,r]*cat(r-u-1)
            rows = [w for w,prev in actual_paths(r) if prev < t]
            assert len(rows) == first(t,r)
            assert total == sum(event(w,r) for w in rows)
            counts["path decompositions"] += 1
    return K


def synthetic_counts(p,q,seed):
    """More general inputs satisfying just the per-start monotonicity of K."""
    rng = Random(seed)
    out = {}
    for u in range(q-1):
        upper = 2*B(u)
        for r in range(max(p,u+1),q):
            if seed == 0:
                z = upper
            elif seed == 1:
                z = upper if u == 0 else 0
            elif seed == 2:
                z = upper if u == max(0,p-1) else 0
            else:
                z = rng.randrange(upper+1)
            out[u,r] = upper = z
    return out


def check(p,q,K):
    ell = (q+2)//3
    m = 40*ell
    group = {}
    for r in range(p,q):
        d = 1 << ((r-p+1).bit_length()-1)
        group.setdefault(d,[]).append(r)
    charges = {}
    for r in range(p,q):
        partial = 0
        for t in range(1,r+1):
            partial += K[t-1,r]*cat(r-t)
            charges[t,r] = partial
            assert partial <= first(t,r)
            if r > max(t,p):
                now = partial*B(m-r)
                old = charges[t,r-1]*B(m-r+1)
                assert r**3*now**2*(m-r) <= (r-1)**3*old**2*(m-r+1)
                assert r*now <= (r-1)*old
                counts["decay comparisons"] += 1
    C = {}
    for d,I in group.items():
        n = I[-1]
        ratios = []
        for t in range(1,n+1):
            numerator = sum(charges.get((t,r),0)*B(m-r) for r in I)
            denom = sum(first(t,r)*B(m-r) for r in range(p,n+1))
            if len(I)==d and d<max(t,p):
                block = sum(first(t,r)*B(m-r) for r in I)
                assert denom <= 9*block
            ratios.append(Q(numerator,denom))
        C[d] = max(ratios)
    maxes = {d:max(c for z,c in C.items() if z >= d) for d in group}
    scale = lcm(*(z.denominator for z in maxes.values()))
    tails = {r:int(maxes[d]*scale) for d,I in group.items() for r in I}
    assert all(tails[r] == scale*sum(maxes[d]-maxes.get(2*d,0)
              for d,I in group.items() if I[-1] >= r) for r in range(p,q))
    # Test conditional laws for V=v.  v=m is the single-cut case.
    ends = list(range(q,m+1)) if q <= 8 else [q,q+1,2*q,m//2,m-1,m]
    for v in ends:
        for t in range(1,q):
            s = range(max(t,p),q)
            lhs = sum(charges[t,r]*B(v-r) for r in s)
            rhs = sum(first(t,r)*tails[r]*B(v-r) for r in s)
            assert scale*lhs <= (16 if v==m else 32)*rhs
            counts["boundary estimates"] += 1
    # Explicit convolution for i<p. Its formula is in [L, Section 3].
    for i in range(1,p):
        weights = {t:Q(i*B(i)*first(p-i,t-i),t*B(t)) for t in range(p,q)}
        projected = {}
        for r in range(p,q):
            assert first(i,r) == sum(weights[t]*first(t,r) for t in range(p,r+1))
            projected[r] = sum(weights[t]*charges[t,r] for t in range(p,r+1))
        for v in ends:
            lhs = sum((charges[i,r]+projected[r])*B(v-r) for r in range(p,q))
            rhs = sum(first(i,r)*tails[r]*B(v-r) for r in range(p,q))
            assert scale*lhs <= 64*rhs
            counts["convolution estimates"] += 1


if __name__ == "__main__":
    for p,q in ((1,4),(2,5),(2,8),(3,7),(5,8)):
        for kind in range(4):
            check(p,q,real_counts(p,q,kind))
    for p,q in ((1,32),(2,34),(11,42),(24,43),(17,65),(48,71)):
        for seed in range(6):
            check(p,q,synthetic_counts(p,q,seed))
    print(dict(counts))
    print("All exact checks passed.")
