"""Exact checks for 'The width of the missing pairs ...'. Python 3.10+."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb, lcm
from random import Random

if not __debug__:
    raise SystemExit("Assertions must be enabled.")


def N(m):
    return comb(2*m, m)


def D(m):
    return N(m)//(m+1)


def layer(m):
    for a in combinations(range(2*m), m):
        yield sum(1 << i for i in a)


def signs(a, m):
    return sum(1 << (s-1) for s in range(1, m+1)
               if (a & ((1 << (2*s-1))-1)).bit_count() >= s)


def bits(v):
    while v:
        bit = v & -v
        yield bit.bit_length()-1
        v ^= bit


def boundary(m):
    """Compare direct and maximal-rejection tests on shifted families."""
    rng = Random(38100+m)
    masks = sorted(layer(m))
    paths = [list(bits(a)) for a in masks]
    nums = [signs(a, m).bit_count() for a in masks]
    size = len(paths)
    allbits = (1 << size)-1
    rev = lambda i: size-i-1
    assert all(masks[i] ^ masks[rev(i)] == (1 << (2*m))-1
               for i in range(size))
    lower = [sum(1 << k for k, path in enumerate(paths)
                 if all(x >= y for x, y in zip(path, upper)))
             for upper in paths]
    high = [0]*size
    for i in range(size):
        for k in bits(lower[i]):
            high[k] |= 1 << i

    def visit(accepted, rejected):
        free = allbits ^ (accepted | rejected)
        if not free:
            yield accepted
            return
        i = (free & -free).bit_length()-1
        if not lower[i] & accepted:
            yield from visit(accepted, rejected | lower[i])
        yes = accepted | high[i]
        no = rejected | lower[rev(i)]
        if not yes & no:
            yield from visit(yes, no)

    def samples():
        if m <= 4:
            yield from visit(0, 0)
            return
        perm = list(range(size))
        for _ in range(32):
            rng.shuffle(perm)
            yes = no = 0
            for i in perm[:rng.randint(1, size//3)]:
                if not ((yes | high[i]) & (no | lower[rev(i)])):
                    yes |= high[i]
                    no |= lower[rev(i)]
            yield yes

    tested = 0
    for yes in samples():
        no = allbits ^ yes
        bad = sum(1 << i for i in bits(no) if no >> rev(i) & 1)
        maximal = sum(1 << i for i in bits(no) if high[i] & no == 1 << i)
        direct = max((nums[i]-nums[k] for i in bits(bad)
                      for k in bits(lower[i] & bad)), default=-1)
        frontier = max((nums[i]+nums[k]-m for i in bits(maximal)
                        for k in bits(maximal) if lower[i] >> rev(k) & 1),
                       default=-1)
        assert direct == frontier
        if direct >= 0:
            assert size//2-yes.bit_count() >= 1 << min(direct, m-1)
        tested += 1
    return tested


def example(m):
    """Enumerate sign patterns, then count actual paths separately."""
    n = m-2
    counts = Counter(signs(a, m) for a in layer(m))
    assert len(counts) == 1 << m
    for k in range(1, n//2+1):
        def f(t):
            u = (t >> 2).bit_count()
            return bool((t & 2 and u >= k) or (t & 1 and u >= n-k+1))
        rejected = [s for s in counts if not f(s) and not f((1 << m)-1-s)]
        assert len(rejected) == 2*sum(comb(n, j) for j in range(k))
        assert max((u ^ v).bit_count() for u in rejected for v in rejected
                   if u & ~v == 0) == k-1
        missing = N(m)//2-sum(c for s, c in counts.items() if f(s))
        assert missing == sum((k+2-r)*(D(r-1)+D(r-2))*D(m-r)
                              for r in range(2, k+2))
        assert 2*missing*(n+1)*4 >= k*N(m)
    return n//2


def intervals(max_m):
    """Clear denominators and test all subintervals when appropriate."""
    regular = narrow = 0
    den = 1
    for m in range(1, max_m+1):
        den = lcm(den, m+1)
        for b in range(m//2+1, m+1):
            a = m-b+1
            low, high = F(a, m+1), F(1, 2)
            mid = F(a*(m+2), (m+2)**2//4)-1
            radius = F(1, (m+1)**2)
            grid = {low, high, mid, mid+radius, mid-radius,
                    (low+high)/2, F(a, m), (F(a, m)+low)/2}
            for L in range(m+1):
                assert min(1, F(a, L+1)) >= low*F(2*m-L, m)
            for gamma in grid:
                if gamma < low or gamma > high:
                    continue
                p, q = gamma.as_integer_ratio()
                unit = 2*p*den
                d = [min(unit, max(0, unit+q*(den-2*a*(den//(L+1)))))
                     for L in range(m+1)]
                assert d[0] == 0 and d[m] == unit
                valid = gamma <= mid
                if valid:
                    for x in range(m+1):
                        for y in range(m+1-x):
                            assert d[x]+d[y] <= d[x+y]
                else:
                    assert d[m//2]+d[m-m//2] > unit
                regular += 1
                if m >= 6 and gamma <= F(a, m):
                    e = [max(0, 2*unit-2*a*q*(den//(L+1)))
                         for L in range(m)] + [unit]
                    assert e[0] == 0 and e[m-1] <= unit
                    for x in range(m+1):
                        for y in range(m+1-x):
                            assert e[x]+e[y] <= e[x+y]
                    narrow += 1
    return regular, narrow


def neighbours(m, family):
    """Maximum intersection with a member on each layer, by Boolean DP."""
    size = 1 << (2*m)
    values = [-1]*size
    for a in family:
        values[a] = m
    for v in range(size-1, 0, -1):
        if values[v] < 0:
            continue
        w, t = v, values[v]-1
        while w:
            b = w & -w
            w -= b
            values[v-b] = t  # All subsets of a fixed size have that value.
    hist = Counter()
    for v in range(size):
        if values[v] < 0:
            values[v] = max(values[v-(1 << i)] for i in bits(v))
        hist[v.bit_count(), values[v]] += 1
    return [sum(hist[m-k+l, t] for t in range(m-k, m+1))
            for k in range(m+1) for l in range(m+1)]


def blocks(m):
    """Independent block formula on every target layer."""
    return [[sum(comb(2*s-1, t)*comb(2*m-2*s+1, m-k+l-t)
                 for t in range(max(0, s-k), 2*s)
                 if 0 <= m-k+l-t <= 2*m-2*s+1)
             for k in range(m+1) for l in range(m+1)]
            for s in range(1, m+1)]


def margin(m, a):
    """Exact first-return surplus, without floating point square roots."""
    g = F(a, m+1)
    counts = [0]+[2*D(r-1)*N(m-r) for r in range(1, m+1)]
    assert sum(counts) == N(m)
    surplus = F(0)
    prev = 0
    for r in range(1, m+1):
        h = min(F(r*(r-1), m*(m+1-r)), 1/g-2)
        observed = min(1, F(a, m+1-r))
        assert h >= prev and observed >= g*(1+F(r, m)+h)
        prev = h
        surplus += counts[r]*h
    x = surplus/N(m)
    if 5*a <= 2*(m+1):
        assert 100*a*x*x >= 1
    else:
        assert a >= F(3, 2)*F((m+2)**2//4, m+2)
    return g*(1+x/2)


def sets(m):
    """Take genuine unshifted supersets and check every mixed neighbourhood."""
    rng = Random(1109+m)
    rows = list(zip(*blocks(m)))
    rank = {a: signs(a, m).bit_count() for a in layer(m)}
    universe = (1 << (2*m))-1
    tested = 0
    for b in range(m//2+1, m+1):
        a = m-b+1
        core = {v for v in rank if rank[v] >= b}
        assert len(core) == a*D(m)
        free = [v for v in rank if v < (v ^ universe)
                and v not in core and (v ^ universe) not in core]
        rng.shuffle(free)
        extra = [v if rng.randrange(2) else v ^ universe for v in free]
        threshold = F(a*(m+2), (m+2)**2//4)-1
        max_regular = min(len(free), int(threshold*N(m))-len(core))
        limit = min(len(free), N(m)*a//m-len(core))
        margin_limit = margin(m, a)
        extra_uniform = min(len(free), int(margin_limit*N(m))-len(core))
        for n in sorted({0, max_regular, max_regular//2, extra_uniform,
                         limit if m >= 6 else -1}):
            if n < 0:
                continue
            family = core | set(extra[:n])
            gamma = F(len(family), N(m))
            observed = neighbours(m, family)
            vectors = []
            if gamma <= margin_limit:
                vectors.append([F(1, m)]*m)
            if gamma <= threshold:
                d = [min(1, max(0, 1+(F(1, 2)-F(a, L+1))/gamma))
                     for L in range(m+1)]
                vectors.append([y-x for x, y in zip(d, d[1:])])
            if m >= 6 and gamma <= F(a, m):
                e = [max(0, 2-F(a, L+1)/gamma) for L in range(m)]+[1]
                vectors.append([y-x for x, y in zip(e, e[1:])])
            assert vectors
            for weights in vectors:
                assert sum(weights) == 1 and min(weights) >= 0
                for v, row in zip(observed, rows):
                    assert v >= 2*gamma*sum(x*y for x, y in zip(weights, row))
                    tested += 1
    return tested


if __name__ == "__main__":
    print("Shifted families checked:", sum(boundary(m) for m in range(1, 7)))
    print("Early-pivot examples:", sum(example(m) for m in range(4, 11)))
    print("Regular and narrow interval grids:", *intervals(56))
    margins = [margin(m, a) for m in range(1, 53)
               for a in range(1, (m+1)//2+1)]
    print("First-return surplus checks:", len(margins))
    print("Neighbourhood comparisons:", sum(sets(m) for m in range(1, 9)))
    print("PASS: boundary, interval weights, exact deficits and set counts")
