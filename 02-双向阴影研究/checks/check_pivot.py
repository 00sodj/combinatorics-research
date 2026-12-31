"""Exact checks for 'A sharp threshold for a prescribed block'.

Python 3.10+, no third-party packages. Run without -O. The short finite
certificate uses two counts with distinct states. The other checks are
regression tests for the proof, not the proof of its unbounded claims.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def C(a, b):
    return comb(a, b) if 0 <= b <= a else 0


def counts(n, r, d, indices, k, l):
    # Count the sets of size r-k+l by their observed threshold bits.
    # Each transition samples a whole interval of labels.
    size = r - k + l
    dp = {(0, 0): 1}
    prev = 0
    for bit, i in enumerate(indices):
        t = d + 2*i - 1
        nxt = defaultdict(int)
        for (used, mask), val in dp.items():
            for a in range(min(t-prev, size-used) + 1):
                if size-used-a > n-t:
                    continue
                yes = (used+a+k >= d+i)
                nxt[used+a, mask | (yes << bit)] += val * comb(t-prev, a)
        dp, prev = nxt, t
    result = [0] * (1 << len(indices))
    for (used, mask), val in dp.items():
        result[mask] += val*C(n-prev, size-used)
    assert sum(result) == comb(n, size)
    return result


def walk_count(n, d, indices, k, l):
    # A distinct calculation, one step at a time by height and mask.
    bits = {d+2*i-1: 1 << b for b, i in enumerate(indices)}
    dp = {(2*k-d, 0): 1}
    for t in range(1, n+1):
        nxt = defaultdict(int)
        for (old, mask), val in dp.items():
            for h in (old-1, old+1):
                if abs(2*l-h) <= n-t:  # e=0 in this example
                    nxt[h, mask | (bits.get(t, 0) if h > 0 else 0)] += val
        dp = nxt
    return [dp.get((2*l, s), 0) for s in range(1 << len(indices))]


def certificate():
    n, r, d, m, obs = 101, 59, 17, 42, (1, 24, 25, 26, 42)
    def rule(s):
        a, b, c, x, y = [bool(s & (1 << i)) for i in range(5)]
        return (a and y) or (a and b and c and x) or (y and (b or c or x))
    for s in range(32):
        assert rule(s) != rule(31-s)
        for t in range(32):
            if rule(s) and not (s & ~t):
                assert rule(t)
            if rule(s) and rule(t):
                assert s & t
    assert rule(15) and rule(24) and not rule(7) and not rule(16)
    answers = []
    for k in (0, 1):
        x = counts(n, r, d, obs, k, 0)
        assert x == walk_count(n, d, obs, k, 0)
        answers.append((sum(x[s] for s in range(32) if rule(s)),
                        sum(x[s] for s in range(32) if s & 8)))
        print("k =", k, "family and block counts", *answers[-1])
    assert answers == [
        (3603053185578228303492518970, 5620074272966924003012453520),
        (6237753049447854445165659810, 9730275800488652488297033200)]
    (f, a), (g, b) = answers
    assert f*b > g*a
    print("Strict failure at the prescribed index. Cross-product gap", f*b-g*a)
    # The projected two-coordinate law of Section 7. Use only first/last
    # signs as conditions, retaining the other signs for counting.
    group = lambda s: (s & 1) + ((s >> 3) & 2)
    row = counts(n, r, d, obs, 0, 0)
    num = lambda h: sum(w for s, w in enumerate(row) if group(s) == h and rule(s))
    den = lambda h: sum(w for s, w in enumerate(row) if group(s) == h)
    u, v = (F(num(h), den(h)) for h in (1, 2))
    lam = u+(1-u-v)*F(den(3), den(1)+den(3))
    assert 0 <= u and 0 <= v and u+v <= 1 and lam+v <= 1
    print("Nonzero masses at indices 1 and 42", lam, v)
    # Precompute prefixes, ending just before the final label. That
    # label is down exactly when x_42=1 at l=0. For l>=1 it is forced
    # positive as a mark. Count the same rules for all l by reusing dp.
    seen = 0
    for k in range(r+1):
        dp = {(0, 0): 1}
        prev = 0
        for bit, i in enumerate(obs):
            end = d+2*i-1
            nxt = defaultdict(int)
            for (used, mask), w in dp.items():
                for t in range(end-prev+1):
                    nxt[used+t, mask | ((used+t+k >= d+i) << bit)] += w*comb(end-prev, t)
            dp, prev = nxt, end
        assert prev == n-1
        for l in range(m+1):
            size = r-k+l
            row = [dp.get((size, s), 0)+dp.get((size-1, s), 0) for s in range(32)]
            assert sum(row) == comb(n, size)
            lhs = sum(w for s, w in enumerate(row) if rule(s))
            rhs = lam*sum(w for s, w in enumerate(row) if s & 1) + v*sum(w for s, w in enumerate(row) if s & 16)
            assert lhs >= rhs and (k or l or lhs == rhs)
            seen += 1
    print("Mixture verified by exact arithmetic for all", seen, "pairs")


def V(d, i, k):
    return F(C(d+2*i-1, i+k), C(d+2*i-1, i))


def layer(n, size):
    return [sum(1 << i for i in u) for u in combinations(range(n), size)]


def tiny(d, m, e, j):
    # Enumerate actual, possibly unshifted families. Each extra set has
    # to meet every mandatory member in at least d+1 labels.
    n, r = d+2*m+e, d+m
    base = layer(n, r)
    def marks(x):
        return [False]+[(x & ((1 << (d+2*i-1))-1)).bit_count() >= d+i
                        for i in range(1, m+1)]
    A = {x for x in base if all(marks(x)[1:j+1]) or all(marks(x)[j:])}
    H = {x for x in base if marks(x)[j]}
    opt = [x for x in base if x not in A and all((x & y).bit_count() > d for y in A)]
    assert A <= H and len(opt) <= 16
    eta = F((j-1+d)*(m-j+e), (j-1)*(m-j))
    tests = []
    for k, l in product(range(r+1), range(n-r+1)):
        other = layer(n, r-k+l)
        near = {x: sum(1 << b for b, y in enumerate(other) if (x & ~y).bit_count() <= k)
                for x in A.union(opt)}
        def union_size(fam, near=near):
            mask = 0
            for x in fam:
                mask |= near[x]
            return mask.bit_count()
        mult = max(V(d, i, k) for i in range(1, j))*max(V(e, v, l) for v in range(1, m-j+1))
        safe = (k == 0 or k >= d-1) and (l == 0 or l >= e-1)
        tests.append((union_size, union_size(H), mult, safe))
    total = 0
    for t in range(1 << len(opt)):
        extra = [x for i, x in enumerate(opt) if t >> i & 1]
        if any((x & y).bit_count() <= d for x, y in combinations(extra, 2)):
            continue
        family = A.union(extra)
        assert len(family) <= len(H)
        assert (eta-1)*len(H ^ family) <= (eta+1)*(len(H)-len(family))
        for union, count, mult, safe in tests:
            val = union(family)
            assert count-val <= mult*(len(H)-len(family))
            assert not safe or (mult*len(H) <= count and val*len(H) >= count*len(family))
        total += 1
    print("Ground-set check (d,m,e,j)", (d, m, e, j), "families", total, "pairs", len(tests))
    return total*len(tests)


def boundary_test():
    cases = 0
    for d in range(3, 41):
        q = lambda a: F(sum((a+1-h)*comb(d+1, h) for h in range(a+1)), 1 << d)
        for k in range(1, d):
            assert (q(k)-q(0) < k) == (k <= d-2)
            assert k < d-1 or q(k)-q(0) == k
            cases += 1
    print("Strict and endpoint coefficient checks", cases)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain active.")
    certificate()
    boundary_test()
    total = sum(tiny(d, 3, e, 2) for d, e in [(0,0),(1,0),(0,1),(1,1),(2,0),(0,2),(3,0),(0,3)])
    print("Total direct family / neighbourhood checks", total)
    print("PASS")
