"""Direct finite checks of the projection theorem in path-join.tex.

No input files, solver, or nonstandard modules. Run with
    python -I -B -S check_path_join.py
"""
from functools import lru_cache
from itertools import combinations
from math import comb


if not __debug__:
    raise SystemExit("Enable assertions.")


def path(A, n):
    z = [0]
    for j in range(n):
        z.append(z[-1] + (1 if A >> j & 1 else -1))
    return tuple(z)


def entries(m):
    # All paths, in an order listing larger paths first.
    A = [sum(1 << j for j in up) for up in combinations(range(2*m), m)]
    return A, [path(a, 2*m) for a in A]


def certify(m, s, A, Z, rows):
    # Branch on every path, excluding all downward consequences
    # of rejection, and both left and right conflicts on acceptance.
    n = len(A)
    t = 2*s-1
    lo = (1 << t)-1
    hi = (1 << (2*m))-1-lo
    down, forbidden = [], []
    for i, a in enumerate(A):
        down.append(sum(1 << j for j in range(n)
                        if all(x >= y for x, y in zip(Z[i], Z[j]))))
        assert down[-1] >> i << i == down[-1]
        forbidden.append(sum(1 << j for j, b in enumerate(A)
                             if (a ^ b) & lo == lo or (a ^ b) & hi == hi))

    # Exact simultaneous minima, one 32-bit digit per inequality.
    # An offset in each digit keeps every candidate vector nonnegative.
    needed = sorted(set(row for row in rows if min(row) < 0))
    if not needed:
        needed = [(0,)*n]
    assert all(sum(map(abs, row)) < 1 << 29 for row in needed)
    def pack(digits):
        return sum(w << (32*j) for j, w in enumerate(digits))
    origin = pack([1 << 30]*len(needed))
    guard = origin << 1
    weight = tuple(pack(v) for v in zip(*needed))

    def minimum(a, b):
        flags = ((guard+a-b) & guard) >> 31
        mask = flags*((1 << 32)-1)
        return (b & mask) | (a & ~mask)

    @lru_cache(None)
    def rec(untested, banned):
        if not untested:
            return 1, origin
        bit = untested & -untested
        i = bit.bit_length()-1
        low = untested & ~down[i]
        count, opt = rec(low, banned & low)
        if not bit & banned:
            rem = untested-bit
            extra, best = rec(rem, (banned | forbidden[i]) & rem)
            count += extra
            opt = minimum(opt, best + weight[i])
        return count, opt

    count, opt = rec((1 << n)-1, 0)
    assert opt == origin  # The empty family always gives equality.
    states = rec.cache_info().currsize
    rec.cache_clear()
    return count-1, states


def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0


def coefficients(m, s, A, Z):
    # Each row is a linear functional of the accepted path indicators.
    # Verify the mark-by-mark stronger inequality using three separate
    # excess terms. The double-excess term uses both absolute halves.
    n = len(A)
    t = 2*s-1
    r = 2*m-t
    z0 = min(t, r)
    zs = tuple(range(1, z0+1, 2))
    index = {z: i for i, z in enumerate(Z)}
    base = {}
    for z in zs:
        F = [int(abs(x[t]) == z) for x in Z]
        L, R, D = [0]*n, [0]*n, [0]*n
        for x in Z:
            if x[t] != z:
                continue
            L[index[tuple(map(abs, x[:t]))+x[t:]]] += 1
            R[index[x[:t]+tuple(map(abs, x[t:]))]] += 1
            D[index[tuple(map(abs, x))]] += 1
        assert sum(F) == 2*sum(L) == 2*sum(R) == 2*sum(D)
        base[z] = F, L, R, D
    paths = [(b.bit_count(), path(b, 2*m)) for b in range(1 << (2*m))]
    a, b = s-1, m-s
    AL, AR = C(2*a, a), C(2*b, b)
    out = []
    for k in range(m+1):
        for l in range(m+1):
            G = {z: [0]*n for z in (*zs, None)}
            upper = 0
            for size, p in paths:
                if size != m-k+l:
                    continue
                j = 2*k+p[t]
                z = abs(j)
                Q = tuple(min(2*k+v, i, 2*m-i) for i, v in enumerate(p))
                G[z if z <= z0 else None][index[Q]] += 1
                upper += j > 0
            out.append(tuple(n*sum(v)-2*upper for v in zip(*G.values())))
            CL, CR = C(2*a, a-k), C(2*b, b-l)
            for z in zs:
                i, j = (t+z)//2, (r+z)//2
                bl, br = C(t, i), C(r, j)
                al, ar = bl*CL, br*CR
                el = C(t, i-k)*AL-al
                er = C(r, j-l)*AR-ar
                assert min(el, er) >= 0
                den = AL*AR*bl*br
                out.append(tuple(den*g-al*ar*f-el*ar*x-al*er*y-el*er*d
                                 for g, f, x, y, d in zip(G[z], *base[z])))
            if sum(G[None]):
                v = base[z0][1 if t <= r else 2]
                out.append(tuple(sum(v)*g-sum(G[None])*w
                                 for g, w in zip(G[None], v)))
    return out


def raw_check(m, A, Z):
    # Independent check of membership at every target B and depth k.
    total = 0
    for b in range(1 << (2*m)):
        p = path(b, 2*m)
        size = b.bit_count()
        for k in range(max(0, m-size), min(m, 2*m-size)+1):
            choices = [x for a, x in zip(A, Z) if (a & ~b).bit_count() <= k]
            Q = tuple(min(2*k+v, i, 2*m-i) for i, v in enumerate(p))
            assert Q in choices
            assert tuple(map(max, zip(*choices))) == Q
            total += 1
    return total


def transitions(limit):
    # At equal positive heights, count the two possible next moves
    # under each conditioning used in the absolute-value lemma.
    total = 0
    for n in range(1, limit+1):
        @lru_cache(None)
        def count(j, h, z, forbid):
            if j == n:
                return int(h == z)
            if h < 0 or (h == 0 and j >= forbid):
                return 0
            return (count(j+1, h+1, z, forbid)
                    + count(j+1, abs(h-1), z, forbid))

        for j in range(n):
            for h in range(1 if j % 2 else 2, j+1, 2):
                for z in range(n % 2, n+1, 2):
                    for i in range(2, n+2, 2):
                        low = count(j, h, z, i)
                        if not low:
                            continue
                        up = count(j+1, h+1, z, i)
                        for end in range(z, n+1, 2):
                            high = count(j, h, end, 0)
                            if high:
                                assert count(j+1, h+1, end, 0)*low >= up*high
                                total += 1
        count.cache_clear()
    return total


if __name__ == "__main__":
    targets = tests = rows_total = inequalities = states = 0
    for m in range(1, 6):
        A, Z = entries(m)
        targets += raw_check(m, A, Z)
        per = []
        for s in range(1, m+1):
            rows = coefficients(m, s, A, Z)
            num, used = certify(m, s, A, Z, rows)
            per.append(num)
            tests += num
            rows_total += num*(m+1)**2
            inequalities += num*len(rows)
            states += used
        print("m", m, "families by mark", *per)
    print("literal targets with depth", targets)
    print("labelled families", tests, "states", states)
    print("neighbourhood rows", rows_total)
    print("rows including conditional refinements", inequalities)
    print("ordered transition checks through 22 steps", transitions(22))
    print("PASS")
