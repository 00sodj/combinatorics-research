"""Exact checks for shadow-both.tex, plus finite tests beyond its scope.

Python 3.10 or newer. Only standard-library integer/rational arithmetic.
Run python check_shadow_both.py without -O. No input files required.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd

if not __debug__:
    raise SystemExit("Assertions are needed. Run without -O.")


def masks(n, r):
    return [sum(1 << j for j in c) for c in combinations(range(n), r)]


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def ratio(z, h, k):
    return Q(choose(z+2*h, h+k), comb(z+2*h, h))


def counts(d, m, e, k=0, l=0):
    """Counts by sign pattern from 2k-d to 2l-e."""
    n = d+2*m+e
    dp = {(2*k-d, 0): 1}
    for s in range(1, n+1):
        nxt = defaultdict(int)
        for (u, x), w in dp.items():
            for v in (u-1, u+1):
                if abs(v+e-2*l) > n-s:
                    continue
                a = x
                if d < s < d+2*m and (s-d) % 2 and v > 0:
                    a |= 1 << ((s-d-1)//2)
                nxt[v, a] += w
        dp = nxt
    out = [0]*(1 << m)
    for (u, x), w in dp.items():
        assert u == 2*l-e
        out[x] += w
    assert sum(out) == comb(n, d+m+l-k)
    return out


def profiles(d, m, e):
    cols = [counts(d, m, e, k) for k in range(d+m+1)]
    cols.extend(counts(d, m, e, 0, l) for l in range(1, e+m+1))
    assert min(cols[0]) > 0

    def prof(events):
        return tuple(sum(col[x] for x in events) for col in cols)

    return prof


def all_positive(m, labels):
    return frozenset(x for x in range(1 << m) if x & labels == labels)


def upsets(m):
    """Enumerate intersecting upsets of subsets, in decreasing bit order."""
    top = (1 << m)-1
    seen = set()

    def visit(x):
        while x:
            if top ^ x not in seen and all(x | (1 << i) in seen
                    for i in range(m) if not x >> i & 1):
                seen.add(x)
                yield from visit(x-1)
                seen.remove(x)
            x -= 1
        if seen:
            yield frozenset(seen)
    yield from visit(top)


def check_signs():
    params = tested = gaps = pivots = strict = balanced = single = 0
    for m in range(1, 6):
        top = (1 << m)-1
        fns = list(upsets(m))
        assert len(fns) == [1, 3, 11, 80, 2645][m-1]
        for d, e in product((0, 1, 3, 6), repeat=2):
            params += 1
            prof = profiles(d, m, e)
            coords = [all_positive(m, 1 << i) for i in range(m)]
            ref = list(map(prof, coords))
            left = [(all_positive(m, (1 << h)-1)) for h in range(m)]
            right = [(all_positive(m, top ^ ((1 << h)-1))) for h in range(m)]
            forced = {evt: prof(evt) for evt in left+right}
            bounds = {}
            for j in range(2, m):
                bounds[j] = [max(ratio(d, h, k) for h in range(1, j))
                             for k in range(1, d+m+1)] + [
                             max(ratio(e, h, l) for h in range(1, m-j+1))
                             for l in range(1, e+m+1)]
            for f in fns:
                tested += 1
                a = prof(f)
                p = max(i+1 for i in range(m) if top ^ ((1 << i)-1) in f)
                q = min(i for i in range(1, m+1) if (1 << i)-1 in f)
                assert p <= q
                for h in range(p, q):
                    for evt in (left[h], right[h]):
                        g = f | evt
                        assert not any(top ^ x in g for x in g)
                        gains, base = prof(evt-f), forced[evt]
                        assert gains[0] > 0
                        assert all(x*base[0] <= y*gains[0]
                                   for x, y in zip(gains[1:], base[1:]))
                        gaps += 1
                if p == q:
                    pivots += 1
                    base = ref[p-1]
                    loss = base[0]-a[0]
                    assert loss >= 0
                    if p in (1, m):
                        assert f == coords[p-1]
                    else:
                        for x, y, r in zip(a[1:], base[1:], bounds[p]):
                            assert (y-x)*r.denominator <= loss*r.numerator
                    if d+e and f != coords[p-1]:
                        assert loss > 0
                        strict += 1
                if d == e == 0 and len(f)*2 == 1 << m:
                    assert p == q
                    base = ref[p-1]
                    assert a[0] == base[0] and all(x >= y for x, y in zip(a, base))
                    if f != coords[p-1]:
                        assert all(a[k] > base[k] for k in range(1, p))
                        assert all(a[m+l] > base[m+l] for l in range(1, m-p+1))
                    balanced += 1
                # Exploratory only: does one rescaled coordinate suffice?
                if any(b[0] >= a[0] and all(x*b[0] >= y*a[0]
                       for x, y in zip(a[1:], b[1:])) for b in ref):
                    single += 1
    print("Sign parameters, functions, gap extensions, common indices, strict cases,"
          " balanced self-dual:", params, tested, gaps, pivots, strict, balanced)
    print("Exploratory rescaled single-coordinate witnesses:", single, "of", tested, flush=True)


def check_cutoff():
    tested = low_count = 0
    for m in range(1, 8):
        freq = [Counter() for _ in range(m+1)]
        for mask in masks(2*m, m):
            low_count += 1
            height = x = 0
            stops = []
            for i in range(2*m):
                height += 1 if mask >> i & 1 else -1
                if i % 2 == 0 and height > 0:
                    x |= 1 << (i//2)
                if not height:
                    stops.append((i+1)//2)
            for h in range(1, m+1):
                s = min(t for t in stops if t >= h)
                freq[h][x | ((1 << s)-1)] += 1
        for k in range(1, m+1):
            weights = [ratio(0, h, k)-ratio(0, h-1, k) for h in range(1, m+1)]
            assert min(weights) >= 0 and sum(weights) == ratio(0, m, k)
            high = counts(0, m, 0, k)
            for x in range(1 << m):
                assert sum(w*freq[h][x] for h, w in enumerate(weights, 1)) == high[x]
                tested += 1
    print("Cutoff identity, low paths and high sign masses:", low_count, tested, flush=True)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


@lru_cache(maxsize=8192)
def det(matrix):
    if not matrix:
        return 1
    return sum((-1)**j*x*det(tuple(row[:j]+row[j+1:] for row in matrix[1:]))
               for j, x in enumerate(matrix[0]) if x)


def rays(vs):
    """All extreme rays of all candidate-optimal nonnegative price cones.

    With s positive coordinates an extreme ray requires s-1 independent
    ties with other candidates, after restricting to that support. The
    cofactor vector is a generator of the corresponding nullspace.
    """
    n = len(vs[0])
    out = set()
    for v in vs:
        rows = [tuple(a-b for a, b in zip(v, u)) for u in vs if v != u]
        for s in range(1, min(n, len(rows)+1)+1):
            for sub in combinations(rows, s-1):
                for supp in combinations(range(n), s):
                    M = tuple(tuple(row[i] for i in supp) for row in sub)
                    z = tuple((-1)**j*det(tuple(r[:j]+r[j+1:] for r in M))
                              for j in range(s))
                    if max(z) < 0:
                        z = tuple(-x for x in z)
                    if min(z) <= 0:
                        continue
                    w = [0]*n
                    divisor = gcd(*z)
                    for i, x in zip(supp, z):
                        w[i] = x//divisor
                    if all(dot(w, row) >= 0 for row in rows):
                        out.add(tuple(w))
    axes = {tuple(int(i == j) for j in range(n)) for i in range(n)}
    assert axes <= out
    return [(z, max(dot(z, v) for v in vs)) for z in out]


def enumerate_families(n, R, t, shifted):
    d, m, e = t-1, R-t+1, n-2*R+t-1
    layer = sorted(masks(n, R))
    index = {x: j for j, x in enumerate(layer)}
    compatible = [sum(1 << j for j, y in enumerate(layer) if (x & y).bit_count() >= t)
                  for x in layer]
    forced = []
    for x in layer:
        prior = 0
        if shifted:
            for i, j in combinations(range(n), 2):
                if x >> j & 1 and not x >> i & 1:
                    prior |= 1 << index[x ^ (1 << j) ^ (1 << i)]
        forced.append(prior)
    shadow_layers = [masks(n, R-k) for k in range(1, R+1)]
    shadow_layers += [masks(n, R+l) for l in range(1, n-R+1)]
    shadows = [tuple(sum(1 << j for j, y in enumerate(level)
                         if (x & y) in (x, y)) for level in shadow_layers) for x in layer]
    prof = profiles(d, m, e)
    vs = [(0,)*(n+1)]
    blocks = defaultdict(set)
    for j in range(1, m+1):
        p = prof(all_positive(m, 1 << (j-1)))
        vs.append((p[0],)+tuple(-x for x in p[1:]))
        for core in masks(n, d+2*j-1):
            fam = sum(1 << i for i, x in enumerate(layer) if (x & core).bit_count() >= d+j)
            blocks[fam].add(j)
    tests = rays(vs)
    cache, total, selectors = {}, 0, 0

    def visit(fam, available, shad):
        nonlocal total, selectors
        total += 1
        size = fam.bit_count()
        if d == e == 0 and size*2 == len(layer):
            selectors += 1
        v = (size,)+tuple(-z.bit_count() for z in shad)
        if v not in cache:
            must_be_block = False
            for weights, best in tests:
                score = dot(weights, v)
                # This tests every nonnegative price, beyond the proven threshold.
                assert score <= best, (n, R, t, weights, v, best)
                if score == best and size:
                    assert weights[0] > 0
                    if d == e == 0 and not any(weights[1:R]+weights[R+1:n]):
                        assert size*2 == len(layer)
                    else:
                        must_be_block = True
            cache[v] = must_be_block
        if cache[v]:
            assert fam in blocks, (n, R, t, fam, v)
        if fam in blocks:
            assert all(v == vs[i] for i in blocks[fam])
        while available:
            b = available & -available
            available ^= b
            i = b.bit_length()-1
            if fam & forced[i] == forced[i]:
                visit(fam | b, available & compatible[i],
                      tuple(x | y for x, y in zip(shad, shadows[i])))
    visit(0, (1 << len(layer))-1, (0,)*n)
    return total, selectors, len(cache), len(tests)


if __name__ == "__main__":
    check_signs()
    check_cutoff()
    triples = total = 0
    for n in range(2, 11):
        shifted = n >= 8
        records = [enumerate_families(n, R, t, shifted)
                   for R in range(1, min(n//2, 4)+1)
                   for t in range(1, R+1)]
        families, selectors, profile_count, ray_count = map(sum, zip(*records))
        triples += len(records)
        total += families
        print(f"n={n:2} {'shifted' if shifted else 'all    '}: {len(records):2} parameter pairs,"
              f"{families:10} families, {selectors:6} selectors,"
              f"{profile_count:6} profiles, {ray_count:6} rays", flush=True)
    print("Totals (R <= min(n/2, 4), complements available):", triples, total)
    print("All finite inequalities and equality checks passed.")

