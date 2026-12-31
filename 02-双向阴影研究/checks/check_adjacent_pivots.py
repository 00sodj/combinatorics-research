"""Exact tests of Adjacent pivots without a deficit bound.

Run python -I -B -S check_adjacent_pivots.py with normal assertions.
Only standard library modules are used.  No input files are required.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions")


def geometry(m):
    n = 1 << m
    up = [sum(1 << y for y in range(n) if x & y == x) for x in range(n)]
    down = [sum(1 << y for y in range(n) if x & y == y) for x in range(n)]
    return up, down


def optimize(m, j, up, down, coeffs, values):
    # All q=[j+1] and [j,m] supersets are forced, as are the negatives
    # obtained by taking complements. At every node the unassigned set
    # determines all constraints remaining on its members.
    n = 1 << m
    first, last = (1 << (j+1))-1, n-(1 << (j-1))
    yes = up[first] | up[last]
    no = down[n-1-first] | down[n-1-last]
    assert not yes & no
    free = ((1 << n)-1) ^ (yes | no)
    # x=1 forces each y>=x positive and each y<=complement(x) negative.
    # No free zero vector is possible. All forced positives then meet.
    assert not free & 1
    force = [up[x] | down[n-1-x] for x in range(n)]

    width = len(values)
    zero = (0,)*width
    memo = {}
    def vector(mask):
        if not mask:
            return zero
        if mask in memo:
            return memo[mask]
        indices = [x for x in range(n) if mask >> x & 1]
        v = tuple(sum(row[x] for x in indices) for row in coeffs)
        memo[mask] = v
        return v

    @lru_cache(None)
    def solve(mask):
        if not mask:
            return 1, zero
        # The highest numbered free word is maximal by inclusion.
        x = mask.bit_length()-1
        c0, v0 = solve(mask & ~down[x])
        c1, v1 = solve(mask & ~force[x])
        value = vector(mask & up[x])
        return c0+c1, tuple(min(a, b+c) for a, b, c in zip(v0, v1, value))

    count, score = solve(free)
    states = solve.cache_info().currsize
    original = vector(yes)
    solve.cache_clear()
    for i, (a, b, v) in enumerate(zip(original, score, values)):
        assert a+b >= v, (m, j, i, a+b-v)
    return count, states


def paths(m, k, l):
    for up in combinations(range(1, 2*m+1), m-k+l):
        height, word = 2*k, 0
        ends = [0] if k == 0 else []
        for i in range(1, 2*m+1):
            height += 1 if i in up else -1
            if i % 2 and height > 0:
                word |= 1 << (i//2)
            if not height:
                ends.append(i//2)
        assert height == 2*l
        yield word, ends


def counts(m):
    n = 1 << m
    grid = range(m+1)
    base = [0]*n
    cuts = {(i, h): [0]*n for i in grid for h in grid}
    active = {(i, h): [0]*m for i in grid for h in grid}
    for word, ends in paths(m, 0, 0):
        base[word] += 1
        left = [(1 << min(x for x in ends if x >= i))-1 for i in grid]
        right = [n-(1 << max(x for x in ends if x <= m-h)) for h in grid]
        for i, h in cuts:
            affect = left[i] | right[h]
            cuts[i, h][word | affect] += 1
            for s in range(m):
                active[i, h][s] += (affect >> s) & 1
    targets = {}
    for k, l in cuts:
        data = Counter(w for w, _ in paths(m, k, l))
        assert sum(data.values()) == comb(2*m, m-k+l)
        targets[k, l] = [data[x] for x in range(n)]
    assert base == targets[0, 0] == base[::-1]
    return base, cuts, active, targets


def verify(m, j, geom, tables):
    base, cuts, active, targets = tables
    N, M = sum(base), sum(base)//2
    signs = [(x >> (j-1)) & 3 for x in range(1 << m)]
    t = sum(a for a, u in zip(base, signs) if u == 1)
    assert 4*t == comb(2*j, j)*comb(2*(m-j), m-j)
    delta = [a*((u == 1)-(u == 2)) for a, u in zip(base, signs)]
    assert sum(delta) == 0
    # The numerator of 2*t*w is t + delta dot f.
    coeffs, values = [], []
    for (i, h), data in cuts.items():
        p, q = active[i, h][j-1:j+1]
        coeffs.append([4*t*(v-u)-(p-q)*d for u, v, d in zip(base, data, delta)])
        values.append(t*(p+q))
    for (k, l), data in targets.items():
        p = sum(a for a, u in zip(data, signs) if u & 1)
        q = sum(a for a, u in zip(data, signs) if u & 2)
        omega = comb(2*m, m-k)*comb(2*m, m-l)
        assert min(p, q)*N*N >= M*omega + int(k+l > 0)
        coeffs.append([2*t*(N*N*v-omega*u) - N*N*(p-q)*d
                       for u, v, d in zip(base, data, delta)])
        values.append(t*(N*N*(p+q)-2*M*omega))
    return optimize(m, j, *geom, coeffs, values)


def main(last=6):
    pairs = tests = states = 0
    for m in range(2, last+1):
        tables, geom = counts(m), geometry(m)
        for j in range(1, m):
            count, size = verify(m, j, geom, tables)
            print("m", m, "j", j, "rules", count, "states", size, flush=True)
            pairs += count
            states += size
            tests += count*2*(m+1)**2
    print(f"PASS through m={last}, {pairs} rule/mark pairs, {states} states, {tests} comparisons.")


if __name__ == "__main__":
    main()
