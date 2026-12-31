"""Exact verification for 'A logarithmic loss and a two-position solution'.

Only the Python standard library is needed. Small sign rules are tested
against the full joint cut laws. The last part uses exact counts at large
ranks. The finite checks supplement the general proofs in the paper.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
from random import Random

if not __debug__:
    raise SystemExit("Enable Python assertions before running this check.")


def N(n):
    return comb(2*n, n)


def cat(n):
    return N(n)//(n+1)


def low_walks(m):
    """Literal bridge enumeration, independent of the excursion counts."""
    for up in combinations(range(2*m), m):
        up = set(up)
        word, z, zeros = 0, 0, [0]
        for t in range(2*m):
            z += 1 if t in up else -1
            if t % 2 == 0:
                if z > 0:
                    word |= 1 << (t//2)
            elif z == 0:
                zeros.append((t+1)//2)
        yield (tuple(zeros), word)


def blocks(m):
    """Every partition and sign orientation, weighted by Catalan counts."""
    cats = [cat(i) for i in range(m)]

    def rec(zeros, word, mult):
        lo = zeros[-1]
        if lo == m:
            yield ((zeros, word), mult)
        for hi in range(lo+1, m+1):
            cnt = mult*cats[hi-lo-1]
            yield from rec(zeros+(hi,), word, cnt)
            yield from rec(zeros+(hi,), word | ((1 << hi)-(1 << lo)), cnt)

    return dict(rec((0,), 0, 1))


def full_cuts(m):
    """Record the exact count contributed by each tail value to each cut."""
    hist = blocks(m)
    assert sum(hist.values()) == N(m)
    if m <= 8:
        assert Counter(low_walks(m)) == hist
    size = 1 << (m-2)
    fixed = [0] * (m+1)**2
    coeffs = [[0]*size for _ in fixed]
    active = [[0]*len(fixed) for _ in range(5)]
    first = [[0]*m for _ in range(m)]
    overlap = [[0]*m for _ in range(m)]
    for (zeros, word), cnt in hist.items():
        ends = [next(r for r in zeros if r >= i) for i in range(m+1)]
        starts = [next(v for v in reversed(zeros) if v <= m-h) for h in range(m+1)]
        for i, r in enumerate(ends[:-1]):
            if 2 <= r < m:
                first[i][r] += cnt
                pat = (1 << r)-3  # + - + ... +
                if (word & ((1 << r)-1)) in (pat, 2):
                    overlap[i][r] += cnt
        for i, r in enumerate(ends):
            left = word | ((1 << r)-1)
            for h, v in enumerate(starts):
                k = (m+1)*i+h
                after = left | ((1 << m)-(1 << v))
                if after & 2:
                    coeffs[k][after >> 2] += cnt
                elif after & 1 and (after >> 2) == size-1:
                    fixed[k] += cnt
                if r >= 2 or v < 2:
                    active[2][k] += cnt
                if r >= 3 or v < 3:
                    active[3][k] += cnt
                if r >= 4 or v < 4:
                    active[4][k] += cnt
    for t in range(1, m):
        for r in range(2, m):
            assert first[t][r] == ret(t, r)*N(m-r)
            assert overlap[t][r] == both(t, r)*N(m-r)
    assert fixed[0] == cat(m-2)
    return fixed, coeffs, active


def monotone(n):
    """Truth tables of all monotone Boolean functions up to dimension 5."""
    tables = [0, 1]
    for k in range(n):
        tables = [u | (v << (1 << k)) for u in tables for v in tables
                  if u & ~v == 0]
    assert len(tables) == [2, 3, 6, 20, 168, 7581][n]
    return [x for x in tables if x & 1 == 0 and x]


def samples(n):
    if n <= 5:
        return monotone(n)
    rng = Random(76831+n)
    size = 1 << n
    rules = set()
    for s in range(1, size):
        rules.add(sum(1 << u for u in range(size) if (u & s) == s))
        rules.add(sum(1 << u for u in range(size) if (u & s)))
    for _ in range(96):
        weights = [rng.randrange(12) for _ in range(n)]
        cutoff = rng.randint(1, sum(weights))
        rules.add(sum(1 << u for u in range(size)
                      if sum(w for i, w in enumerate(weights) if u >> i & 1)
                      >= cutoff))
    return sorted(rules)


def verify_rules(m):
    fixed, coeffs, active = full_cuts(m)
    size = 1 << (m-2)
    total = N(m)
    exc = 2*cat(m-2)
    table = samples(m-2)
    tests = 0
    for g in table:
        good = [u for u in range(size) if g >> u & 1]
        q = next(s for s in range(3, m+1) if (1 << (s-2))-1 in good)
        counts = [a+sum(row[u] for u in good)
                  for a, row in zip(fixed, coeffs)]
        lo = counts[0]
        assert lo*(m+1) >= total >= 2*lo
        assert counts[2*(m+1)] == 2*lo-exc
        ok3 = counts[3*(m+1)] >= 2*lo
        if m <= 7 or q <= m-2:
            assert ok3
        tail = ((1 << (m-2))-1) ^ ((1 << (q-3))-1)
        if all((u in good) == bool(u & tail) for u in range(size)):
            diff = 6*sum(cat(r-3)*cat(m-r) for r in range(q, m+1))
            assert counts[3*(m+1)]-counts[2*(m+1)] == diff
            assert ok3 == (q <= m-2 or (q == m-1 and m <= 29) or m <= 7)
        for s in ([3, 4] if m >= 8 else [3]):
            # u_s = exc / (# bridges with R_2 < s). Clear denominators.
            den = total-active[s][2*(m+1)]
            assert 0 < exc*total <= den*lo
            if s == 3:
                assert 3*(m-1)*exc == den
            feasible = True
            for k, value in enumerate(counts):
                slack = ((value-lo)*total-lo*active[2][k])*den
                slack -= exc*total*(active[s][k]-active[2][k])
                if k == 2*(m+1):
                    assert slack == 0
                if slack < 0:
                    feasible = False
                tests += 1
            assert feasible == (s == 4 or ok3)
    return len(table), tests


def ret(t, r):
    return 0 if r < t else t*N(t)*N(r-t)//r


def both(t, r):
    if r < t or t < 2:
        return 0
    if r == 2:
        return 2
    return 2*sum(cat(u-2)*cat(r-u-1) for u in range(2, t))


def edge_cases():
    tests = 0
    for m in range(3, 501):
        for q in range(max(3, m-2), m+1):
            delta = 6*sum(cat(r-3)*cat(m-r) for r in range(q, m+1))
            assert (delta >= 2*cat(m-2)) == (
                q <= m-2 or (q == m-1 and m <= 29) or m <= 7)
            tests += 1
    return tests


def barrier(q):
    # q=2^k+1 gives k complete dyadic intervals. Keep all ratios exact.
    m, j = 40*q, 2*q
    h = m-j+1
    small = [N(i) for i in range(j+1)]
    cats = [small[i]//(i+1) for i in range(j+1)]
    large = [N(m)]
    for r in range(1, j+1):
        large.append(large[-1]*(m-r+1)//(4*(m-r+1)-2))
    assert large[j-1] == N(h)
    pi = [h*large[j-1]*small[j-1-v]//(m-v)*small[v] for v in range(j)]
    assert sum(pi) == large[0]
    Q = sum(pi[v]//small[v]*2*cats[v-2] for v in range(2, q))
    assert 24**2 * Q**2 * q >= large[0]**2
    # Compute nu_t(r)B_{r,t} as a count by the final excursion split.
    joint = [[0]*q for _ in range(q)]
    joint[2][2] = 2*large[2]
    for r in range(3, q):
        acc = 0
        for t in range(3, r+1):
            acc += 2*cats[t-3]*cats[r-t]
            joint[t][r] = acc*large[r]
        assert acc == 2*cats[r-2]
    scales, d = [], 1
    while d <= q-2:
        right = min(q-1, 2*d)
        start = d+1
        num, den = 0, 1
        for t in range(1, right+1):
            x = sum(joint[t][start:right+1])
            y = sum((t*small[t]*small[r-t]//r)*large[r]
                    for r in range(max(t, 2), right+1))
            if x*den > num*y:
                num, den = x, y
        assert den > 0 and 0 < num <= den
        if right == 2*d:
            assert 192**2*d*num*num >= den*den
        scales.append((Fraction(num, den), sum(pi[2:right+1])))
        d *= 2
    T = [max(x for x, _ in scales[i:]) for i in range(len(scales))]
    P = [v for _, v in scales]
    cost = sum((x-y)*p for x, y, p in zip(T, T[1:]+[0], P))
    assert cost == sum(x*(p-v) for x, p, v in zip(T, P, [0]+P[:-1]))
    assert 432*cost >= (len(scales)-1)*Q
    return len(scales), cost//Q, (1000*cost)//Q


def main():
    rules = tests = 0
    for m in range(3, 11):
        nr, nt = verify_rules(m)
        rules += nr
        tests += nt
        print(f"m={m}: {nr} rules, {nt} exact cut tests")
    print(f"Total: {rules} rules, {tests} exact cut tests")
    print(f"Checked {edge_cases()} terminal boundary cases through m=500.")
    for q in (5, 9, 17, 33, 65, 129, 257):
        scales, whole, milli = barrier(q)
        print(f"q={q}: {scales} groups, cost / Q in "
              f"[{whole}.{milli % 1000:03d}, {(milli+1)//1000}."
              f"{(milli+1) % 1000:03d})")
    print("PASS: two-position weights, exact boundary and logarithmic loss")


if __name__ == "__main__":
    main()
