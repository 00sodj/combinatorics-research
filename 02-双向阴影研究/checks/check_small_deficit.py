"""Exact finite proof for the cut comparison with few missing sign-word pairs.

Python 3.10+ standard library. All inequalities over integers and fractions.
Usage: python -B check_small_deficit.py
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb

MAX_D = 4095
HALF = Q(1, 2)


def require(ok, *detail):
    if not ok:
        raise AssertionError(detail)


@cache
def B(n):
    return comb(2 * n, n)


@cache
def C(n):
    return B(n) // (n + 1)


@cache
def N(n, h):
    """Bridges of size n whose last excursion has size >= h."""
    return 2 * sum(B(n - i) * C(i - 1) for i in range(h, n + 1))


@cache
def F(a, d, h):
    """Size a+d, first a signs positive, last excursion size >= h."""
    m = a + d
    same = sum(C(m - i) * C(i - 1) for i in range(h, m + 1))
    change = sum(C(i) * (N(m - i, h) // 2) for i in range(a, m))
    return same + change


def take(hist, k):
    """Largest k entries from a histogram, in compressed form."""
    for x in sorted(hist, reverse=True):
        if k <= 0:
            break
        t = min(k, hist[x])
        yield x, t
        k -= t


@cache
def top(n, b, bit):
    """Top bridge multiplicities given <= b plus signs and first bit bit."""
    if n == 0:
        return ((1, 1),)
    hist = Counter()
    for a in range(1, n + 1):
        if a * bit > b:
            break
        for y, count in top(n - a, b - a * bit, 1 - bit):
            hist[C(a) * y] += count
    return tuple(take(hist, MAX_D))


@cache
def multiplicity(n, x):
    """Run formula for the sign word x, least significant bit first."""
    if n == 0:
        return 1
    a = 1
    while a < n and ((x >> a) & 1) == (x & 1):
        a += 1
    return C(a) * multiplicity(n - a, x >> a)


@cache
def moved(n, b):
    """Move weight down the subset lattice, preserving upper bounds."""
    h = round(34 * Q(29, 10) ** (n - 8) / Q(8, 5) ** (b - 5))
    w = {x: multiplicity(n, x) for x in range(1 << n) if x.bit_count() <= b}
    total = sum(w.values())
    for x in sorted(w, key=lambda z: (-z.bit_count(), z)):
        y = (x - 1) & x
        while y and w[x] > h:
            amount = min(w[x] - h, max(0, h - w[y]))
            w[x] -= amount
            w[y] += amount
            y = (y - 1) & x
    require(sum(w.values()) == total == C(n) * (b + 1))
    return tuple(take(Counter(w.values()), MAX_D))


def value(hist, d):
    total = 0
    for x, ct in hist:
        t = min(ct, d)
        total += t * x
        d -= t
        if not d:
            break
    return total


@cache
def bound(n, d):
    """Upper bound for any downset of size at most d in a size-n bridge."""
    if d == 0:
        return Q(0)
    if d >= 1 << n:
        return Q(1)
    require(n >= 1 and d <= MAX_D, n, d)
    b = d.bit_length() - 1
    hist = Counter()
    for bit in (0, 1):
        hist.update(dict(top(n, b, bit)))
    prob = Q(value(take(hist, d), d), B(n))
    if 6 <= n <= 18 and prob > Q(49, 100):
        prob = min(prob, Q(value(moved(n, b), d), B(n)))
    return min(prob, Q(b + 1, n + 1))


@cache
def left(n, k):
    """Size n to the right of r; any forced suffix length."""
    if not k:
        return Q(0)
    require(1 <= k <= MAX_D and k < 1 << n, n, k)
    return max(bound(n, k), left(n - 1, k // 2))


@cache
def middle(w):
    """One free choice of orientation per pair is fixed by the first run."""
    if not w:
        return ((1, 1),)
    hist = Counter()
    for a in range(1, w + 1):
        for y, count in middle(w - a):
            hist[C(a) * y] += count
    return tuple(take(hist, MAX_D))


@cache
def fringe(n, u, d, h):
    """A projected bridge has size u+n+d, with final excursion >= h."""
    total = N(u + n + d, h)
    require(total > 0)
    out = []
    for a in range(1, n):
        for b in range(1, n - a + 1):
            x = 2 * B(n) * F(a, u, 1) * F(b, d, h)
            y = total * C(a) * C(b)
            w = n - a - b
            out.append((x, y, w))
    return tuple(out)


def compare(n, u, d, alpha, cap, h):
    """Only nonconstant pairs need be considered. At most cap-1 more are lost."""
    coefficients = [(alpha.numerator * x - alpha.denominator * y, w)
                    for x, y, w in fringe(n, u, d, h)]
    if all(z <= 0 for z, w in coefficients):
        return True
    total = sum(z * (B(w) // 2 if w else 1) for z, w in coefficients)
    costs = Counter()
    for z, w in coefficients:
        if z < 0:
            for y, ct in middle(w):
                costs[-z * y] += ct
    return total + value(take(costs, cap - 1), cap - 1) <= 0


@cache
def envelope(n, k):
    """Uniform upper bound on left(t,k) for all t >= n."""
    if n >= 36:
        return Q(k.bit_length(), n + 1)
    return max(left(n, k), envelope(n + 1, k))


def insert(table, key, k, alpha):
    q = table.setdefault(key, {})
    if k not in q or q[k] < alpha:
        q[k] = alpha


def limits(m0, D, table):
    ell = D.bit_length()
    ns = nr = 0
    for p in range(2, 2 * ell + 1):
        for b in range(2, ell):
            m = max(m0, 2 * p + b)
            for a in range(b + 1):
                r = p + a
                # Group k with the same floor(D/k) and the same lower rank.
                max_k = D >> a
                tie = ((D + (1 << b)) // 2) >> a
                first = 1 << (b - a)
                while first <= max_k:
                    j = D // first
                    k = min(D // j, max_k)
                    if first <= tie:
                        k = min(k, tie)
                    add = int(m == 2 * p + b and first > tie)
                    alpha = envelope(m + add - r, k)
                    require(alpha <= HALF, m0, D, p, b, r, k, m + add, alpha)
                    ns += 1
                    for d in range(a + 1):
                        v = r - d
                        for u in range(min(p, j.bit_length() - d)):
                            cap = j >> (u + d)
                            n = v - u
                            if alpha * (n + 1) <= 1:
                                continue
                            if alpha + bound(n, cap) <= HALF:
                                continue
                            nr += 1
                            insert(table, (n, u, d), cap, alpha)
                    first = k + 1
    print(f"m >= {m0:2d} D <= {D:4d} groups {ns:6d} to profiles {nr:6d}", flush=True)


def main():
    table = {}
    m0 = 14
    while True:
        D = min(MAX_D, (3 + m0 % 3) * (1 << (m0 // 3)) - 4)
        limits(m0, D, table)
        if D == MAX_D:
            break
        m0 += 1
    tests = profiles = 0
    print("Retained coordinate triples", len(table), flush=True)
    for (n, u, d), cases in sorted(table.items()):
        prev = Q(-1)
        for cap, alpha in sorted(cases.items(), reverse=True):
            if alpha <= prev:
                continue
            prev = alpha
            profiles += 1
            for h in range(1, n + u + d + 1):
                tests += 1
                require(compare(n, u, d, alpha, cap, h), n, u, d, alpha, cap, h)
    print("Profiles", profiles, "last-excursion tests", tests)
    print("Largest retained prefix", max(n + u + d for n, u, d in table))
    print("Subset transfers", moved.cache_info().currsize)
    print("PASS")


if __name__ == "__main__":
    main()
