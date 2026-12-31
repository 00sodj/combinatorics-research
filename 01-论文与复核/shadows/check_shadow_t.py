"""Independent exact tests for shadow-t.tex.

Python 3.10 or newer. No external libraries, random sampling or floating
point calculations. Run with python check_shadow_t.py.
The finite checks complement the mathematical proof and do not replace it.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd
import sys

if not __debug__:
    sys.exit("Run without -O so that assertions remain active.")


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def masks(n, k):
    return [sum(1 << i for i in xs) for xs in combinations(range(n), k)]


def candidate(n, R, t, j, k):
    if not j:
        return 0
    d = t-1
    u = d+2*j-1
    return sum(choose(u, q)*choose(n-u, R-k-q)
               for q in range(max(d+j-k, 0), R-k+1))


def ratio_grid():
    tests = edge = 0
    for d in range(16):
        for h in range(26):
            for k in range(1, 46):
                a = choose(d+2*h, h+k)
                b = comb(d+2*h, h)
                c = choose(d+2*h+2, h+1+k)
                e = comb(d+2*h+2, h+1)
                assert (c*b-a*e)*(h+d+1)*(h+1) == k*(k-d)*c*b
                i = h+1
                u = d+2*i-1
                assert (i+k)*c*comb(u, d+i) == i*e*choose(u, d+i-k)
                tests += 1
        for m in range(2, 21):
            n, R = d+2*m, d+m
            rows = [[candidate(n, R, d+1, j, k) for k in range(R+1)]
                    for j in range(1, m+1)]
            for j, (v, w) in enumerate(zip(rows, rows[1:]), 1):
                assert v[0] < w[0] if d else v[0] == w[0]
                for k in range(1, R+1):
                    if d or k <= j:
                        assert v[k]*w[0] > w[k]*v[0]
                    else:
                        assert v[k]*w[0] == w[k]*v[0]
                    edge += 1
    print("Prefix identities and balanced adjacent ratios:", tests, edge, flush=True)


def paths(n, R, d, k):
    for inc in masks(n, R-k):
        p = [2*k-d]
        for i in range(n):
            p.append(p[-1]+(1 if inc >> i & 1 else -1))
        assert p[-1] == 2*R-d-n
        yield tuple(p)


def signs(p, d, m):
    return sum(1 << i for i in range(m) if p[d+2*i+1] > 0)


def ordered(p, q):
    return all(a <= b for a, b in zip(p, q))


def update(p, s, bit, d, m, signed):
    lo = max(p[s-1], p[s+1])-1
    hi = min(p[s-1], p[s+1])+1
    if (s-d) % 2:
        positive = p[s] > 0
        if signed or d < s < d+2*m:
            if positive:
                lo = max(lo, 1)
            else:
                hi = min(hi, -1)
    else:
        positive = p[s-1] > 0 and p[s+1] > 0
    assert hi-lo in (0, 2)
    z = hi if bit == (positive if signed else 1) else lo
    return p[:s]+(z,)+p[s+1:]


def check_couplings():
    groups = states = same = opposite = lifted = 0
    for n in range(2, 9):
        for R in range(1, n):
            for d in range(max(0, 2*R-n), R):
                m = R-d
                moves = list(product(range(1, n), range(2)))
                pools = defaultdict(list)
                for k in range(R+1):
                    for p in paths(n, R, d, k):
                        pools[k, signs(p, d, m)].append(p)
                for x in range(1 << m):
                    start = tuple(range(-d, 0)) + tuple(
                        0 if not i % 2 else (1 if x >> (i//2) & 1 else -1)
                        for i in range(2*m+1)) + tuple(range(-1, d+2*m-n-1, -1))
                    assert start in pools[0, x]
                for (k, x), block in list(pools.items()):
                    groups += 1
                    states += len(block)
                    graph = {p: Counter(update(p, s, b, d, m, False)
                                        for s, b in moves) for p in block}
                    for p in block:
                        for q, w in graph[p].items():
                            assert q in graph and graph[q][p] == w
                        if not k:
                            assert graph[p] == Counter(update(p, s, b, d, m, True)
                                                       for s, b in moves)
                    todo, seen = [block[0]], {block[0]}
                    while todo:
                        p = todo.pop()
                        fresh = set(graph[p])-seen
                        todo.extend(fresh)
                        seen.update(fresh)
                    assert len(seen) == len(block)
                    if k:
                        for p, q in product(pools[0, x], block):
                            a, b = tuple(map(min, p, q)), tuple(map(max, p, q))
                            assert a in pools[0, x] and b in block
                            for s, bit in moves:
                                assert ordered(update(a, s, bit, d, m, False),
                                               update(b, s, bit, d, m, False))
                                lifted += 1
                low = list(paths(n, R, d, 0))
                for s, b in moves:
                    upd = {p: update(p, s, b, d, m, True) for p in low}
                    for p in low:
                        neg = tuple(-x for x in p)
                        assert update(neg, s, b, d, m, True) == tuple(-x for x in upd[p])
                    for p, q in product(low, repeat=2):
                        if ordered(p, q):
                            assert ordered(upd[p], upd[q])
                            same += 1
                        if all(x+y <= 0 for x, y in zip(p, q)):
                            assert all(x+y <= 0 for x, y in zip(upd[p], upd[q]))
                            opposite += 1
    print("Conditional classes, paths, ordered, opposite, high-low checks:",
          groups, states, same, opposite, lifted, flush=True)


def functions(m):
    """Every increasing family of mutually intersecting subsets."""
    full = (1 << m)-1

    def build(x, members):
        while x:
            allowed = not (members >> (full ^ x) & 1)
            if allowed and all(members >> (x | (1 << i)) & 1
                               for i in range(m) if not x >> i & 1):
                yield from build(x-1, members | (1 << x))
            x -= 1
        yield members

    yield from build(full, 0)


def catalogue(d, m, T, k):
    """Direct walk counts, including the last zero before each observation.

    A state records height, sign mask, last zero time, and its past values.
    """
    n, R = d+2*m+T, d+m
    dp = {(2*k-d, 0, 0 if 2*k == d else -1, ()): 1}
    for s in range(1, n+1):
        nxt = defaultdict(int)
        for (z, x, last, marks), count in dp.items():
            for y in (z-1, z+1):
                if abs(y+T) > n-s:
                    continue
                l = s if y == 0 else last
                if d < s < d+2*m and (s-d) % 2:
                    cur = x | ((1 << ((s-d)//2)) if y > 0 else 0)
                    key = y, cur, l, marks+(l,)
                else:
                    key = y, x, l, marks
                nxt[key] += count
        dp = nxt
    cnt = [0]*(1 << m)
    classes = [[[0]*(1 << m) for _ in range(m)] for _ in range(m)]
    for (z, x, _, marks), count in dp.items():
        assert z == -T and len(marks) == m
        cnt[x] += count
        for i, l in enumerate(marks):
            h = (l-d)//2 if l >= d else 0
            assert 0 <= h <= i
            classes[i][h][x] += count
    assert sum(cnt) == comb(n, R-k)
    return cnt, classes


@lru_cache(None)
def sign_events(m):
    """List all sign events that enter any erasure or comparison step."""
    allx = range(1 << m)
    erase, last = set(), set()
    deviations = []
    for f in functions(m):
        if not f:
            continue
        acc = frozenset(x for x in allx if f >> x & 1)
        j = min(i for i in range(1, m+1) if (1 << i)-1 in acc)
        bit = 1 << (j-1)
        first = m+1
        for i in range(1, m+1):
            b = 1 << (i-1)
            if any((x ^ b) not in acc for x in acc if x & b):
                first = min(i, first)
            lost = tuple(x for x in allx if x & (b-1) == 0 and
                         x in acc and x ^ b not in acc)
            if lost:
                # Earlier arguments have already been set to zero.
                erase.add((i, tuple(x for x in allx if x & ~(b-1) in lost)))
            by_last = tuple(x for x in acc if x.bit_length() == i)
            if by_last:
                assert i >= j
                last.add((i, by_last))
        D = tuple(x for x in allx if x & bit and x not in acc)
        B = tuple(x for x in acc if not x & bit)
        assert first <= j
        deviations.append((first, j, D, B))
    return erase, last, deviations


def total(row, event):
    return sum(row[x] for x in event)


def check_signs():
    cases = funcs = erased = endgroup = groups = strict = 0
    for m in range(1, 6):
        erase, last, deviations = sign_events(m)
        assert len(deviations)+1 == (2, 4, 12, 81, 2646)[m-1]
        for d, T in product((0, 1, 2, 3, 5, 8), (0, 1, 4)):
            n, R = d+2*m+T, d+m
            table = [catalogue(d, m, T, k) for k in range(R+1)]
            cases += 1
            assert min(table[0][0]) > 0
            for k, (cnt, _) in enumerate(table):
                for j in range(1, m+1):
                    assert sum(v for x, v in enumerate(cnt) if x >> (j-1) & 1) == \
                        candidate(n, R, d+1, j, k)
            for events in (erase, last):
                for i, event in events:
                    a = total(table[0][0], event)
                    assert a > 0
                    u = d+2*i-1
                    for k in range(1, R+1):
                        b = total(table[k][0], event)
                        assert b*comb(u, d+i) >= a*choose(u, d+i-k)
                        if events is erase:
                            erased += 1
                        else:
                            endgroup += 1
            for first, j, D, B in deviations:
                funcs += 1
                excess = 0
                for h in range(j):
                    low = table[0][1][j-1][h]
                    dl, bl = total(low, D), total(low, B)
                    assert dl >= bl
                    excess += dl-bl
                    if h < first:
                        assert dl == bl == 0
                        continue
                    den = comb(d+2*h, h)
                    for k in range(1, R+1):
                        high = table[k][1][j-1][h]
                        r = choose(d+2*h, h+k)
                        assert total(high, D)*den <= dl*r
                        assert total(high, B)*den >= bl*r
                        groups += 1
                if (T or j == m) and (D or B):
                    assert excess > 0
                    strict += 1
    print("Parameter triples, nonzero sign functions, erasures, final signs,"
          " deviation comparisons, strict cases:",
          cases, funcs, erased, endgroup, groups, strict, flush=True)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def det(rows):
    if not rows:
        return 1
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in rows[1:]])
               for j, x in enumerate(rows[0]) if x)


def rays(vectors):
    """All extreme rays of each candidate's nonnegative price cone.

    Its boundary hyperplanes are coordinate zeros or value ties with
    another candidate. Cofactors give all candidate directions from
    d-1 such hyperplanes in d dimensions. If a family ties a positive
    combination of generating rays, it ties on each participating ray.
    """
    size = len(vectors[0])
    axes = [tuple(int(i == j) for i in range(size)) for j in range(size)]
    found = set()
    for v in vectors:
        rows = axes+[tuple(x-y for x, y in zip(v, w)) for w in vectors if w != v]
        for mat in combinations(rows, size-1):
            z = tuple((-1)**i*det([r[:i]+r[i+1:] for r in mat]) for i in range(size))
            if max(z) <= 0:
                z = tuple(-x for x in z)
            if min(z) < 0 or not any(z):
                continue
            g = gcd(*z)
            z = tuple(x//g for x in z)
            if all(dot(z, r) >= 0 for r in rows):
                found.add(z)
    assert set(axes) <= found
    return [(z, max(dot(z, v) for v in vectors)) for z in found]


def check_families(n, R, t, shifted):
    level = sorted(masks(n, R))
    idx = {x: i for i, x in enumerate(level)}
    compatible = [sum(1 << i for i, x in enumerate(level) if (x & y).bit_count() >= t)
                  for y in level]
    prior = []
    for x in level:
        need = 0
        if shifted:
            for j in range(n):
                if x >> j & 1:
                    for i in range(j):
                        if not x >> i & 1:
                            need |= 1 << idx[x ^ (1 << i) ^ (1 << j)]
        prior.append(need)
    lowers = [masks(n, R-k) for k in range(1, R+1)]
    shadows = [tuple(sum(1 << i for i, y in enumerate(lev) if y & x == y)
                     for lev in lowers) for x in level]
    d, m = t-1, R-t+1
    values = [(candidate(n, R, t, j, 0),)+tuple(-candidate(n, R, t, j, k)
              for k in range(1, R+1)) for j in range(m+1)]
    tests = rays(values)
    blocks = defaultdict(set)
    for j in range(1, m+1):
        for core in masks(n, d+2*j-1):
            block = sum(1 << i for i, x in enumerate(level) if (x & core).bit_count() >= d+j)
            blocks[block].add(j)
    cache = {}
    count = 0

    def visit(fam, rest, lower):
        nonlocal count
        count += 1
        cardinal = fam.bit_count()
        v = (cardinal,)+tuple(-s.bit_count() for s in lower)
        if v not in cache:
            need_block = False
            for z, best in tests:
                score = dot(z, v)
                assert score <= best, (n, R, t, z, v, best)
                if score == best and cardinal:
                    assert z[0] > 0
                    if t == 1 and n == 2*R and not any(z[1:R]):
                        assert 2*cardinal == len(level)
                    else:
                        need_block = True
                        if n == 2*R-d:
                            assert v == values[m]
            cache[v] = need_block
        if cache[v]:
            assert fam in blocks, (n, R, t, v, fam)
        if fam in blocks:
            assert all(v == values[j] for j in blocks[fam])
        while rest:
            b = rest & -rest
            rest -= b
            i = b.bit_length()-1
            if fam & prior[i] == prior[i]:
                visit(fam | b, rest & compatible[i],
                      tuple(x | y for x, y in zip(lower, shadows[i])))

    visit(0, (1 << len(level))-1, (0,)*R)
    return count, len(cache), len(tests)


if __name__ == "__main__":
    ratio_grid()
    check_couplings()
    check_signs()
    total_cases = total = 0
    for n in range(2, 11):
        shifted = n >= 8
        records = [check_families(n, R, t, shifted)
                   for R in range(1, min(4 if shifted else n-1, n-1)+1)
                   for t in range(1, R+1) if n > 2*R-t]
        families, profiles, nrays = map(sum, zip(*records))
        total_cases += len(records)
        total += families
        print(f"n={n:2} {'shifted' if shifted else 'all    '}: {len(records):2} parameter pairs,"
              f" {families:8} families, {profiles:5} profiles, {nrays:4} price rays", flush=True)
    print(f"Totals: {total_cases} parameter triples and {total} families.")
    print("All finite checks passed.")

