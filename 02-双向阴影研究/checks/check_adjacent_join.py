"""Direct finite checks of the projection theorem in adjacent-join.tex.

No input files, solver, or nonstandard modules. Run with
    python -I -B -S check_adjacent_join.py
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
    t = 2*s
    lo = (1 << (t+1))-1
    hi = (1 << (2*m))-(1 << (t-1))
    down, forbidden = [], []
    for i, a in enumerate(A):
        down.append(sum(1 << j for j in range(n)
                        if all(x >= y for x, y in zip(Z[i], Z[j]))))
        assert down[-1] >> i << i == down[-1]
        forbidden.append(sum(1 << j for j, b in enumerate(A)
                             if (a ^ b) & lo == lo or (a ^ b) & hi == hi))

    if m <= 4:
        def walk(mask, untested, banned):
            if not untested:
                if mask:
                    yield mask
                return
            bit = untested & -untested
            i = bit.bit_length()-1
            yield from walk(mask, untested & ~down[i], banned)
            if not bit & banned:
                yield from walk(mask | bit, untested-bit, banned | forbidden[i])
        scans = literal(m, s, A, Z, walk(0, (1 << n)-1, 0))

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
    if m <= 4:
        assert count-1 == scans
    return count-1, states


def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0


def local_zero(m, s, Z, idx):
    # Coefficients for the means of ell, d, u, a after multiplying
    # each expectation by b_0/4, and for the unnormalized zero count.
    t = 2*s
    f = [int(x[t] == 0) for x in Z]
    LL, RR, U, A = ([0]*len(Z) for _ in range(4))
    for x in Z:
        if x[t] != 0 or x[t-1] < 0 or x[t+1] < 0:
            continue
        l, r = x[:t], x[t:]
        left = (l, tuple(-i for i in l), tuple(map(abs, l)))
        right = (r, tuple(-i for i in r), tuple(map(abs, r)))
        def j(i, h):
            return idx[left[i]+right[h]]
        LL[j(2, 0)] += 1
        LL[j(2, 1)] += 1
        LL[j(1, 0)] -= 1
        RR[j(0, 2)] += 1
        RR[j(1, 2)] += 1
        RR[j(0, 1)] -= 1
        U[j(2, 0)] += 1
        A[j(0, 2)] += 1
    assert sum(f) == 4*sum(LL) == 4*sum(RR) == 4*sum(U) == 4*sum(A)
    return tuple(zip(f, LL, RR, U, A))


def coefficients(m, s, Z):
    n = len(Z)
    t = 2*s
    r = 2*m-t
    z0 = min(t, r)
    zs = tuple(range(2, z0+1, 2))
    index = {z: i for i, z in enumerate(Z)}
    zero = local_zero(m, s, Z, index)
    rows = [tuple(h(row) for row in zero)
            for h in (lambda x: x[1], lambda x: x[2],
                      lambda x: x[1]+x[2]-x[0],
                      lambda x: 2*x[3]-x[0], lambda x: 2*x[4]-x[0])]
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
    a, b = s, m-s
    AL, AR = C(2*a, a), C(2*b, b)
    b0 = AL*AR
    for k in range(m+1):
        for l in range(m+1):
            G = {z: [0]*n for z in (0, *zs, None)}
            for size, p in paths:
                if size != m-k+l:
                    continue
                z = abs(2*k+p[t])
                Q = tuple(min(2*k+v, i, 2*m-i) for i, v in enumerate(p))
                G[z if z <= z0 else None][index[Q]] += 1
            CL, CR = C(2*a, a-k), C(2*b, b-l)
            if CL*CR:
                rows.append(tuple(
                    g*b0*a*b-CL*CR*(a*b*f+k*(b-l)*x+(a-k)*l*y+k*l*(u+v))
                    for g, (f, x, y, u, v) in zip(G[0], zero)))
            for z in zs:
                i, j = (t+z)//2, (r+z)//2
                bl, br = C(t, i), C(r, j)
                al, ar = bl*CL, br*CR
                el = C(t, i-k)*AL-al
                er = C(r, j-l)*AR-ar
                assert el*a >= k*al and er*b >= l*ar
                den = AL*AR*bl*br
                rows.append(tuple(den*g-al*ar*f-el*ar*x-al*er*y-el*er*d
                                  for g, f, x, y, d in zip(G[z], *base[z])))
            if sum(G[None]):
                v = base[z0][1 if t <= r else 2]
                rows.append(tuple(sum(v)*g-sum(G[None])*w
                                  for g, w in zip(G[None], v)))
    return rows


def literal(m, s, A, Z, families):
    # Membership is tested by the defining set distance at every B.
    zero = local_zero(m, s, Z, {z: i for i, z in enumerate(Z)})
    rows = [(k, l) for k in range(m+1) for l in range(m+1)]
    direct = []
    for k, l in rows:
        bs = [b for b in range(1 << (2*m)) if b.bit_count() == m-k+l]
        direct.append([sum(1 << j for j, b in enumerate(bs)
                           if (a & ~b).bit_count() <= k) for a in A])

    def cost(indices):
        ret = []
        for tab in direct:
            union = 0
            for i in indices:
                union |= tab[i]
            ret.append(union.bit_count())
        return ret

    H1, H2 = (cost([i for i, z in enumerate(Z) if z[t] > 0])
              for t in (2*s-1, 2*s+1))
    count = 0
    for mask in families:
        count += 1
        members = [i for i in range(len(A)) if mask >> i & 1]
        F, L, R, _, _ = map(sum, zip(*(zero[i] for i in members)))
        if F:
            lo, hi, den = max(0, F-R), min(F, L), F
        else:
            lo, hi, den = 0, 1, 1
        assert 0 <= lo <= hi <= den
        for w in lo, hi:
            for f, h, j in zip(cost(members), H1, H2):
                assert den*f*len(A) >= 2*len(members)*(w*h+(den-w)*j)
    return count


if __name__ == "__main__":
    total = tests = literal_rows = states = 0
    for m in range(2, 6):
        A, Z = entries(m)
        per = []
        for s in range(1, m):
            rows = coefficients(m, s, Z)
            num, used = certify(m, s, A, Z, rows)
            per.append(num)
            total += num
            tests += num*len(rows)
            states += used
            if m <= 4:
                literal_rows += 2*num*(m+1)**2
        print("m", m, "families by adjacent pair", *per)
    print("literal rows at both weight endpoints", literal_rows)
    print("labelled families", total, "states", states)
    print("conditional and budget rows", tests)
    print("PASS")
