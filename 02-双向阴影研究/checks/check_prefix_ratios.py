"""Exact, independent checks for prefix-ratios.tex. Use Python 3.10+ without -O."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb
from random import Random

if not __debug__:
    raise SystemExit("Enable assertions.")

stats = Counter()


def mask(v):
    return (1 << v) - 1


@lru_cache(None)
def paths(n):
    """Enumerate actual middle walks, grouped by signs and the two cut boundaries."""
    out = Counter()
    for ups in combinations(range(1, 2*n+1), n):
        z = word = 0
        zeros = [0]
        for t in range(1, 2*n+1):
            z += 1 if t in ups else -1
            if not z:
                zeros.append(t//2)
            if t % 2 and z > 0:
                word |= 1 << (t//2)
        left = tuple(next(s for s in zeros if s >= i) for i in range(n+1))
        right = tuple(next(s for s in reversed(zeros) if s <= n-h) for h in range(n+1))
        out[word, left, right] += 1
    return tuple((*key, val) for key, val in out.items())


@lru_cache(None)
def a(n):
    return Q(comb(2*n, n), 4**n)


def check_boundaries(n):
    N = comb(2*n, n)
    rows = paths(n)
    assert sum(c for w, left, right, c in rows) == N
    for i in range(1, n+1):
        for r in range(i, n+1):
            count = sum(c for w, left, right, c in rows if left[i] == r)
            backward = sum(c for w, left, right, c in rows if right[i] == n-r)
            assert backward == count
            assert Q(count, N) == Q(i, r)*a(i)*a(r-i)*a(n-r)/a(n)
            stats["boundary pairs"] += 1


def check_weights(n):
    """Formula (4) for the initial intervals, with and without monotone tilt."""
    for p, q in combinations(range(1, n+1), 2):
        rho = Q(n-q+1, n-p)
        for j in range(p+1, n+1):
            for u in range(p):
                for tilt in (0, 1):
                    weights = [a(v-u)*a(j-v-1)*(q-v)**tilt/(n-v)
                               for v in range(p, min(j,q))]
                    den = sum(weights)
                    num = 0
                    for k in range(1, q-p+1):
                        if k <= len(weights):
                            num += weights[k-1]
                        assert 16*(p-u+k)*q*num**2 >= (rho*k*den)**2
                        stats["interval fractions"] += 1


@lru_cache(None)
def increasing(n):
    if not n:
        return [(0,), (1,)]
    return [a+b for a in increasing(n-1) for b in increasing(n-1)
            if all(x <= y for x,y in zip(a,b))]


def rules(n):
    """All rules through rank 4, systematic subset at 5, seeded samples at 6."""
    if n <= 5:
        good = [f for f in increasing(n) if f[-1]
                and all(not x or not y for x,y in zip(f, reversed(f)))]
        yield from good[::1 if n <= 4 else 23]
        return
    rng = Random(20261229)
    for _ in range(16):
        support = [mask(n) ^ mask(rng.randrange(n-1))]
        for _ in range(rng.randrange(1, 12)):
            z = rng.randrange(1, 1 << n)
            if all(z & y for y in support):
                support.append(z)
        yield tuple(int(any((x & y) == y for y in support)) for x in range(1 << n))


@lru_cache(None)
def terminal(r, t):
    return tuple((w,left,c) for w,left,right,c in paths(r) if left[t] == r)


def check_rule(n, f):
    stats["rules"] += 1
    all_bits = mask(n)
    projected = {}
    for v in range(1,n):
        suffix = all_bits ^ mask(v)
        for w in range(1 << v):
            projected[v,w] = f[w | suffix] * f[(mask(v)^w) | suffix]
    cnt = {}
    base = {}
    for r in range(1,n):
        for t in range(1,r+1):
            bag = terminal(r,t)
            cnt[r,t] = sum(c for w,left,c in bag)
            base[r,t] = Q(sum(c*projected[r,w] for w,left,c in bag), cnt[r,t])
    for p in range(1,n):
        if not f[all_bits ^ mask(p-1)]:
            continue
        for i in range(p):
            neg = {}
            ref = {}
            for r in range(p,n):
                ref[r] = Q(sum(c*projected[r,w] for w,left,right,c in paths(r)
                               if left[i] < p), comb(2*r,r))
                for t in range(1,r+1):
                    neg[r,t] = Q(sum(c*projected[r,w] for w,left,c in terminal(r,t)
                                     if left[i] < p), cnt[r,t])
                for t in range(1,r+1):
                    s = neg[r,t]
                    if t < p:
                        assert s <= neg[r,p]
                    for v in range(p,r+1):
                        assert 4*p*s**2 <= (5*v*ref[v])**2
                        stats["restricted projections"] += 1
            for q in range(p+1,n+1):
                rho = Q(n-q+1, n-p)
                L = max(w for w in range(p-1,q) if f[mask(i) | (all_bits^mask(w))])
                k = L-p+1
                b, minus, plus = {}, {}, {}
                for v in range(p,q):
                    pairs = [(r,t) for r in range(v,q) for t in range(1,r+1)]
                    b[v] = max(base[t] for t in pairs)
                    minus[v] = max(neg[t] for t in pairs)
                    plus[v] = max(base[t]-neg[t] for t in pairs)
                    assert b[v] <= plus[v]+minus[v]
                    if v > L:
                        assert (p-i)*plus[v]**2 <= k**2
                    if not i:
                        assert not plus[v]
                for h in range(1,n-p+1):
                    dw, marginal = Counter(), Counter()
                    gains = simultaneous = P0 = 0
                    for w, left, right, count in paths(n):
                        v, u = right[h], left[i]
                        if not p <= v < q:
                            continue
                        marginal[v] += count
                        if u >= p:
                            continue
                        dw[v] += count
                        forced = mask(u) | (all_bits ^ mask(v))
                        simultaneous += count*f[w|forced]*f[(all_bits^w)|forced]
                        gains += count*(f[w|forced]-f[w])
                        if v <= L:
                            P0 += count
                    assert 2*gains >= simultaneous >= P0
                    S = Q(simultaneous,2)
                    total = sum(b[v]*x for v,x in dw.items())
                    mm = sum(minus[v]*x for v,x in marginal.items())
                    pp = sum(plus[v]*x for v,x in dw.items())
                    assert 3200*q*S**2 >= (rho*mm)**2
                    # The plus bound in Section 5 implies a coefficient below 14.
                    assert 14**2*q*S**2 >= (rho*pp)**2
                    assert 72**2*q*S**2 >= (rho*total)**2
                    stats["mixed comparisons"] += 1
                    if total:
                        stats["nonzero costs"] += 1


if __name__ == "__main__":
    for m in range(2, 9):
        check_boundaries(m)
    for m in (4, 6, 8, 11):
        check_weights(m)
    for m in range(2, 7):
        for f in rules(m):
            check_rule(m, f)
    print(dict(stats))
    print("All exact checks passed.")
