"""Exact checks for arXiv:2612.29788, Conjecture 5.11.

Pure Python 3.10+. No packages, files, or network needed.
Four representations:
  * literal permutation statistics (definition)
  * the finite formula obtained by deleting descending runs after N=i+j+1
  * an independent right-to-left LIS dynamic program
  * brute force over permutations, for small lengths only
All polynomials in x are tuples of integer coefficients in ascending order.
Series in u are truncated to degree i and have polynomial coefficients in x.
The empty permutation is omitted throughout.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations
from math import factorial, comb


def statistics(w):
    """I and J from the definitions, with no insertion recurrences."""
    n = len(w)
    lis = [1] * n
    inv = maj = 0
    for a in reversed(range(n)):
        for b in range(a + 1, n):
            if w[a] > w[b]:
                inv += 1
            else:
                lis[a] = max(lis[a], 1 + lis[b])
        if a and w[a - 1] > w[a]:
            maj += a
    raj = n * (n + 1) // 2 - sum(lis)
    return raj - inv, raj - maj


def append_rank(w, k):
    return tuple(a + (a >= k) for a in w) + (k,)


def skeletons(pi, a, b, i, j):
    """Yield (r, I(sigma)) once per possible positive-defect skeleton."""
    def explore(w, a, b, dmax, r):
        if b == j:
            yield (r, a)
            return
        for d in range(1, min(dmax, j - b) + 1):
            v = append_rank(w, len(w) + 1 - d)
            a1, b1 = statistics(v)
            assert a1 >= a and b1 - b == d + a1 - a
            if a1 <= i and b1 <= j:
                yield from explore(v, a1, b1, d, r + 1)
    yield from explore(pi, a, b, len(pi) - pi[-1], 0)


def trim(v):
    v = list(v)
    while v and not v[-1]:
        v.pop()
    return tuple(v)


def plus(a, b):
    v = [0] * max(len(a), len(b))
    for k, c in enumerate(a):
        v[k] += c
    for k, c in enumerate(b):
        v[k] += c
    return trim(v)


def times(a, b):
    if not a or not b:
        return ()
    v = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                v[i + j] += ai * bj
    return trim(v)


def shift(a, k):
    return (0,) * k + a if a else ()


def linear_power(s, n):
    return tuple(comb(n, r) * (-s) ** r for r in range(n + 1))


def series_mul(A, B):
    C = [()] * len(A)
    for k, ak in enumerate(A):
        for l in range(len(A) - k):
            C[k + l] = plus(C[k + l], times(ak, B[l]))
    return tuple(C)


def series_power(A, n):
    P = ((1,),) + ((),) * (len(A) - 1)
    for _ in range(n):
        P = series_mul(P, A)
    return P


def factor_H(i, bound):
    A = [(1,)] + [()] * i
    for s in range(1, min(bound, i) + 1):
        for k in range(s, i + 1):
            A[k] = plus(A[k], shift(A[k - s], 1))
    return tuple(A)


def denominator(i, j):
    return times(linear_power(2, i + 1), linear_power(1, j))


@lru_cache(maxsize=None)
def kernel(i, j, b, r, h):
    """Contribution after multiplying by the proposed denominator and removing x^(N+r)."""
    H = factor_H(i, i)
    A = series_mul(factor_H(i, b), series_power(H, r))
    H_minus_one = ((),) + H[1:]
    p = ()
    for m in range(h + 1):
        term = times(shift(A[h], m), linear_power(2, i - m))
        p = plus(p, term)
        A = series_mul(A, H_minus_one)
    return times(p, linear_power(1, j - r))


def compute(i, j, N=None):
    """Return numerator over (1-2x)^(i+1) (1-x)^j by direct symbolic evaluation."""
    if N is None:
        N = i + j + 1
    if N < i + j + 1:
        raise ValueError("This cut is too early for the theorem.")
    short = [0] * N
    groups = Counter()
    for n in range(1, N + 1):
        for pi in permutations(range(1, n + 1)):
            a, b = statistics(pi)
            if n < N:
                short[n] += (a, b) == (i, j)
            elif a <= i and b <= j:
                for r, ai in skeletons(pi, a, b, i, j):
                    groups[min(i, pi[-1] - 1), r, i - ai] += 1
    p = times(trim(short), denominator(i, j))
    for (bound, r, h), count in groups.items():
        summand = shift(kernel(i, j, bound, r, h), N + r)
        p = plus(p, tuple(c * count for c in summand))
    return p


def independent_lis_dp(imax, jmax, nmax, total_max=None):
    """Grow the reverse complement, which is equivalent to prepending in w.

    bit k of mask indicates that rank k+1 is the smallest possible last
    value of a strictly increasing subsequence of some positive length.
    The new last value is appended at rank y+1, with y smaller old values.
    The chosen LIS length ending there is h+1. All old endpoints retain
    their contribution. All final counts are exact Python integers.
    """
    if total_max is None:
        total_max = imax + jmax
    yield Counter()
    dp = {(1, 1, 0, 0, 0): 1}
    for n in range(1, nmax + 1):
        counts = Counter()
        for (_, _, _, i, j), val in dp.items():
            counts[i, j] += val
        yield counts
        if n == nmax:
            break
        nxt = defaultdict(int)
        for (mask, last, asc, i, j), count in dp.items():
            # h >= asc - (jmax-j), h <= asc+1, and y-h <= imax-i.
            low_y = max(0, asc - jmax + j)
            high_y = min(n, asc + 1 + imax - i)
            for y in range(low_y, high_y + 1):
                bit = 1 << y
                lower = mask & (bit - 1)
                upper = mask ^ lower
                h = lower.bit_count()
                new_asc = asc + (last <= y)
                ai = i + y - h
                bj = j + new_asc - h
                if ai <= imax and bj <= jmax and ai + bj <= total_max:
                    new_mask = lower | bit | ((upper & (upper - 1)) << 1)
                    nxt[new_mask, y + 1, new_asc, ai, bj] += count
        dp = nxt


def expand(p, q, nmax):
    assert q[0] == 1
    c = []
    for n in range(nmax + 1):
        x = p[n] if n < len(p) else 0
        c.append(x - sum(q[k] * c[n - k] for k in range(1, min(n + 1, len(q)))))
    return c


def check(s, nmax, brute, extra):
    if s < 0 or not (1 <= brute <= nmax):
        raise ValueError("Require s >= 0 and 1 <= brute <= nmax.")
    dp = list(independent_lis_dp(s, s, nmax, s))
    for n in range(1, brute + 1):
        counts = Counter(map(statistics, permutations(range(1, n + 1))))
        assert sum(counts.values()) == factorial(n)
        assert dp[n] == Counter({k: v for k, v in counts.items() if sum(k) <= s})
    print(f"Independent LIS DP agrees with all {sum(factorial(n) for n in range(1, brute+1))} permutations of sizes 1..{brute}.")
    for h in range(s + 1):
        for i in range(h + 1):
            j = h - i
            p = compute(i, j)
            q = denominator(i, j)
            assert sum(c * 2 ** (len(p) - 1 - k) for k, c in enumerate(p)) > 0
            if j:
                assert (-1) ** i * sum(p) > 0
            assert len(p) - 1 == 2 * (i + j) + 1
            assert (i == j == 0 and p[-1] == 1) or (-1) ** (i+j+1) * p[-1] > 0
            assert expand(p, q, nmax) == [row[i, j] for row in dp]
            if h <= extra:
                assert p == compute(i, j, i + j + 2)
            print(f"i={i} j={j}   deg={len(p)-1}   P={p}")
    print(f"All {(s+1)*(s+2)//2} rational functions agree at lengths 0..{nmax}.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--sum", type=int, default=5, help="maximum i+j for checks")
    parser.add_argument("--nmax", type=int, default=28, help="largest n for independent DP")
    parser.add_argument("--brute", type=int, default=8, help="largest n for literal enumeration")
    parser.add_argument("--extra", type=int, default=4, help="max i+j for second cut")
    parser.add_argument("--pair", type=int, nargs=2, metavar=("I", "J"), help="print a single exact formula")
    args = parser.parse_args()
    if args.pair is None:
        check(args.sum, args.nmax, args.brute, args.extra)
    else:
        i, j = args.pair
        if min(i, j) < 0:
            parser.error("I,J must be nonnegative.")
        print("Coefficients from x^0 upwards")
        print("P =", compute(i, j))
        print("Q =", denominator(i, j))
