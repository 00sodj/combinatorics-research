"""Integer verification of bridge tails and the product comparison.

Run python -I -B -S check_join_lifts.py . No other files are required.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb

if not __debug__:
    raise SystemExit("Please enable assertions.")


@lru_cache(None)
def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def kernel_tests():
    count = strict = 0
    for n in range(2, 41):
        for t in range(1, n):
            u = n-t
            # The master recurrence F(a,b) counts the unconstrained lower tail.
            # Cover the two outer zero/full edges by one extra index.
            f = [[0]*(u+4) for _ in range(t+4)]
            for a in range(-1, t+2):
                for b in range(-1, u+2):
                    p, q = a+u-b, b+t-a
                    A = C(t, a)*C(u, b)
                    F = f[a+1][b+1] = A+f[a][b]
                    if min(p, q) < 1:
                        continue
                    assert (q+1)*f[a][b+1] == p*F-(u-b)*A
                    assert (p+1)*f[a+1][b] == q*F-(t-a)*A
                    lo = C(n, p-1)*C(n, p+1)*F*f[a][b]
                    hi = C(n, p)**2*f[a][b+1]*f[a+1][b]
                    assert lo <= hi
                    assert (lo < hi) == bool(A and a*b)
                    count += 1
                    strict += lo < hi
    print("adjacent bridge tails", count, "strict", strict)


def middle_tests():
    rows = 0
    for m in range(1, 42):
        N = C(2*m, m)
        for s in range(1, m+1):
            t = 2*s-1
            # Count the walks directly by summing the negative odd heights.
            def neg(k, l):
                return sum(C(t, s-k-j-1)*C(2*m-t, m-s-l-j)
                           for j in range(min(s-k, m-s+1-l)))

            lft = [neg(k, 0) for k in range(m+1)]
            rgt = [neg(0, k) for k in range(m+1)]
            for k in range(m+1):
                for l in range(m+1):
                    r = neg(k, l)
                    den = C(2*m, m-k+l)
                    x, y = C(2*m, m-k), C(2*m, m-l)
                    assert r*x*y <= 2*den*lft[k]*rgt[l]
                    assert N*den >= x*y
                    rows += 1
    print("joint negative-sign comparisons", rows)


@lru_cache(None)
def upsets(n):
    if n == 0:
        return (0, 1)
    return tuple(a | (b << (1 << (n-1))) for a in upsets(n-1)
                 for b in upsets(n-1) if a & ~b == 0)


@lru_cache(None)
def sides(n):
    K = 1 << n
    return tuple(tuple(i for i in range(K) if r >> i & 1)
                 for r in upsets(n) if r and
                 all((r >> j & 1)+(r >> (K-1-j) & 1) <= 1
                     for j in range(K//2)))


def encode(vec):
    y = 0
    for x in reversed(vec):
        y = (y << 56)+x
    return y


def catalogue(m):
    """Literal lifted bridges, counted without any excursion identities."""
    words = [Counter() for _ in range(m+1)]
    for n in range(2*m+1):
        for up in combinations(range(2*m), n):
            A = sum(1 << j for j in up)
            for k in range(max(0, m-n), min(m, 2*m-n)+1):
                l = k+n-m
                y, w = 2*k, 0
                for j in range(2*m):
                    y += 1 if A >> j & 1 else -1
                    if j % 2 == 0 and y > 0:
                        w |= 1 << (j//2)
                assert y == 2*l
                words[k][w, l] += 1
    return words


def assignments(m, s, hist):
    """Check all products, then their maximal permitted deletions."""
    N = C(2*m, m)
    K = 1 << m
    assert 8*N**3 < 1 << 55
    factors, adjustment, blocks = [], [], []
    for k in range(m+1):
        for l in range(m+1):
            den = C(2*m, m-k+l)
            B = N*den-C(2*m, m-k)*C(2*m, m-l)
            H = sum(hist[k][w, l] for w in range(K) if w >> (s-1) & 1)
            assert sum(hist[k][w, l] for w in range(K)) == den
            factors.append((k, l))
            adjustment.append(2*B-4*N*H)
            blocks.append(N*B)
    costs = []
    for w in range(K):
        base = hist[0][w, 0]
        costs.append(encode([2*N*N*hist[k][w, l]+c*base
                             for (k, l), c in zip(factors, adjustment)]))
    delta = encode(blocks)
    guard = encode([1 << 55]*len(factors))
    count = 0
    for right in sides(m-s+1):
        whole = [0]*(1 << s)
        thin = [0]*(1 << s)
        for v in right:
            for low in range(1 << (s-1)):
                w = (v << (s-1)) | low
                u = w % (1 << s)
                whole[u] += costs[w]
                if u+1 == 1 << s or v+1 == 1 << (m-s+1):
                    thin[u] += costs[w]
        for left in sides(s):
            for table in (whole, thin):
                result = guard+sum(table[j] for j in left)-delta
                assert result & guard == guard
            count += 1
    return count, count*len(factors)


if __name__ == "__main__":
    kernel_tests()
    middle_tests()
    n = rows = 0
    for m in range(1, 9):
        hist = catalogue(m)
        for s in range(1, m+1):
            r = m-s+1
            if max(r, s) > 5 or min(r, s) > 4:
                continue
            a, b = assignments(m, s, hist)
            n += a
            rows += b
    print("products per version", n, "ordered lifts per version", rows)
    print("checks including maximal deletions", 2*rows)
    print("PASS")
