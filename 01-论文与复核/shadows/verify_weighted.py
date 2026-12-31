"""Exact finite stress test for weighted-shadow.tex with no dependencies.

Generate every increasing intersecting Boolean function of up to five
coordinates. Count all +/-1 paths independently via dynamic programming
and check Lemma 5 and Proposition 6 by integer arithmetic. Run with
python verify_weighted.py. These finite checks do not prove the theorem.
"""
from collections import defaultdict
from math import comb


def functions(r):
    full = (1 << r) - 1
    # Descending masks ensure each strict superset has already been assigned.
    def visit(mask, f):
        while mask:
            incompatible = f >> (mask ^ full) & 1
            if not incompatible and all(
                f >> (mask | (1 << i)) & 1
                for i in range(r) if not mask >> i & 1
            ):
                yield from visit(mask - 1, f | (1 << mask))
            mask -= 1
        yield f
    yield from visit(full, 0)


def path_counts(n, r, k):
    dist = {(2*k, 0): 1}
    for s in range(1, n+1):
        following = defaultdict(int)
        for (h, signs), count in dist.items():
            for hnew in (h-1, h+1):
                if abs(hnew - (2*r-n)) > n-s:
                    continue
                pos = (1 << (s//2)) if s % 2 and hnew > 0 else 0
                following[hnew, signs | pos] += count
        dist = following
    counts = [dist[2*r-n, signs] for signs in range(1 << r)]
    assert sum(counts) == comb(n, r-k)
    return counts


def vote(n, r, k, j):
    return sum(comb(2*j-1, q)*comb(n-2*j+1, r-k-q)
               for q in range(max(0, j-k), r-k+1))


def verify(n, r, funcs):
    table = [path_counts(n, r, k) for k in range(r+1)]
    stats = {j: [vote(n, r, k, j) for k in range(r+1)] for j in range(1, r+1)}
    coords = {j: sum(1 << mask for mask in range(1 << r) if mask >> (j-1) & 1)
              for j in range(1, r+1)}
    for f in funcs:
        if not f:
            continue
        accepted = [mask for mask in range(1 << r) if f >> mask & 1]
        j = next(i for i in range(1, r+1) if f >> ((1 << i) - 1) & 1)
        a = [sum(t[mask] for mask in accepted) for t in table]
        c = stats[j]
        delta = c[0] - a[0]
        assert 0 < a[0] <= c[0]
        if f == coords[j]:
            assert a == c
        else:
            m = 0
            if n > 2*r:
                m = (n-2*r)*comb(n-2*j, r-j)//(n-2*j)
            elif j == r:
                m = 1
            assert delta*j >= m*comb(2*j-2, j-1)
        for k in range(1, r+1):
            num = comb(2*j-2, j-1-k) if k < j else 0
            den = comb(2*j-2, j-1)
            assert den*(c[k]-a[k]) <= delta*num
            assert j*c[0]*a[k] >= c[k]*(j*a[0] + min(k,j)*delta)
            if k >= j:
                assert a[k] == c[k] == comb(n, r-k)


if __name__ == '__main__':
    for r in range(1, 6):
        funcs = list(functions(r))
        for n in range(2*r, 2*r+13):
            verify(n, r, funcs)
        print(f"R={r}, {len(funcs)} Boolean functions, 13 ground-set sizes passed")
