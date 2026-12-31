"""Checks for Window tests using actual mixed neighbourhoods.

Run with python -I -B -S check_windows.py. Uses only the standard library.
The tests use finite bridges without the asymptotic spacing assumption.
"""
from collections import Counter
from itertools import combinations
from math import comb, log, sqrt
from random import Random

if not __debug__:
    raise SystemExit("Please leave assertions enabled.")


def bridge_counts(n, t, k, l):
    r = n//2-k+l
    return {2*k+2*u-t: comb(t, u)*comb(n-t, r-u)
            for u in range(max(0, t+r-n), min(t, r)+1)}


def check_laws(n, t, k, l, checks):
    m = n//2
    v = n-t
    law = bridge_counts(n, t, k, l)
    vol = sum(law.values())
    assert vol == comb(n, m-k+l)
    neg = sum(a for x, a in law.items() if x < 0)
    assert 0 <= 2*neg <= vol
    if neg:
        assert -1 in law and 2*k < t and 2*l < v
    else:
        assert 2*k > t or 2*l > v
    # Coupling-based upper bound on bias with a common count of flips.
    left, right, tail = (k, l, t) if k <= l else (l, k, v)
    modal = comb(t, t//2)*comb(v, v//2)
    assert ((vol-2*neg)*comb(n, m)*m <=
            2*vol*modal*(left*m+(right-left)*min(tail, m)))
    checks["bias bounds"] += 1
    # Ratios at opposite atoms, compared as integers.
    for x in (-x for x in law if x < 0):
        numer = denom = 1
        for j in range(1, x+1):
            numer *= (t-x+2*j-2*k)*(v-x+2*j-2*l)
            denom *= (t-x+2*j+2*k)*(v-x+2*j+2*l)
        assert numer*law[x] == denom*law[-x] and 0 <= numer <= denom
        checks["opposite atom ratios"] += 1
    p = (m-k+l)/n
    sigma = sqrt(t*v/n)
    mu = 2*sigma*(k/t+l/v)
    if 0 < p < 1 and mu >= 2:
        factor = 1 if 0.1 <= p <= 0.9 else -log(min(p, 1-p))
        below = sum(a for x, a in law.items() if x <= 0.1*mu*sigma)
        if below:
            assert log(below)-log(vol) <= -factor*mu**2/25+1e-10
        if neg:
            assert log(neg)-log(vol) >= -6*factor*mu**2-1e-10
        checks["large-drift bounds (floating point)"] += 1
    if 0 < p < 1 and neg and mu > 0:
        for x in range(-1, -int(sigma)-1, -2):
            if x not in law:
                continue
            a, b = 0.5-k/t+x/(2*t), 0.5+l/v-x/(2*v)
            # Check the entropy estimates of Section 6.
            def rel(u):
                return ((u*log(u/p) if u > 0 else 0) +
                        ((1-u)*log((1-u)/(1-p)) if u < 1 else 0))

            ent = t*rel(a)+v*rel(b)
            if 0.1 <= p <= 0.9:
                assert ent <= (mu+1)**2/0.36+1e-8
            else:
                assert ent <= (1-2*log(min(p, 1-p)))*(mu+1)**2+1e-8
            checks["entropy estimates (floating point)"] += 1


def check_interpolation(n, pts, checks):
    # The inequality after clearing positive square roots is rational.
    for t, s, v in combinations(pts, 3):
        # mu_s <= mu_t sqrt(odds_t/odds_s) + mu_v sqrt(odds_s/odds_v).
        # Multiply all terms by sqrt(n*odds_s)/2, test both coefficients.
        for k, l in ((1, 0), (0, 1)):
            left = (k*(n-s)+l*s)*(n-t)*v
            right = ((k*(n-t)+l*t)*(n-s)*v +
                     (k*(n-v)+l*v)*s*(n-t))
            assert left <= right
            checks["interpolation coefficients"] += 1


def check_reduction(m, marks, limits, checks):
    """Direct high-layer enumeration for an increasing height rule."""
    n = 2*m
    masks = [(1 << t)-1 for t in marks]

    def heights(b, k):
        return tuple(2*k+2*(b & mask).bit_count()-t
                     for mask, t in zip(masks, marks))

    def accept(h):
        return (all(x > -a for x, a in zip(h, limits)) and
                (any(x >= a for x, a in zip(h, limits)) or
                 2*sum(x > 0 for x in h) > len(h)))

    layers = [[] for _ in range(n+1)]
    for b in range(1 << n):
        layers[b.bit_count()].append(b)
    paths = {a: heights(a, 0) for a in layers[m] if accept(heights(a, 0))}
    assert all((a & b) != 0 for a in paths for b in paths)
    cap = [min(t, n-t, 3) for t in marks]
    trimmed = [h for h in paths.values() if all(
        x <= b for x, b in zip(h, cap))]
    assert trimmed
    mins = [min(h[j] for h in trimmed) for j in range(len(marks))]
    for k in range(m+1):
        for l in range(m+1):
            for b in layers[m-k+l]:
                high = heights(b, k)
                reached = any((a & ~b).bit_count() <= k for a in paths)
                # The capped path is the largest feasible low witness.
                c = b
                for _ in range(k):
                    c |= c+1
                for _ in range(l):
                    c ^= 1 << (c.bit_length()-1)
                assert c.bit_count() == m and (c & ~b).bit_count() <= k
                assert heights(c, 0) == tuple(
                    min(x, t, n-t) for x, t in zip(high, marks))
                assert reached == accept(heights(c, 0))
                for j in range(len(marks)):
                    if not reached and high[j] >= mins[j]:
                        assert any(x < v for h, (x, v) in
                                   enumerate(zip(high, cap)) if h != j)
                    checks["true failure reductions"] += 1


if __name__ == "__main__":
    tests = Counter()
    for n in range(2, 35, 2):
        pts = list(range(1, n, 2))
        check_interpolation(n, pts, tests)
        for t in pts:
            for k in range(n//2+1):
                for l in range(n//2+1):
                    check_laws(n, t, k, l, tests)
    # Include large feasible and infeasible lifts, and off-center pin choices.
    random = Random(106)
    for n in (64, 128, 256, 512):
        for _ in range(320):
            t = random.randrange(1, n, 2)
            k = random.randrange(t//2+1)
            l = random.randrange((n-t)//2+1)
            check_laws(n, t, k, l, tests)
    check_reduction(5, [1, 5, 9], [1, 3, 1], tests)
    check_reduction(6, [3, 5, 7, 9], [3, 3, 5, 3], tests)
    for label, value in tests.items():
        print(label, value)
    print("PASS")
