"""Exact classification of the maximum ordinary greedy-tree error through n=125.

Run python check_minimal.py [first_order [last_order]]. Python 3.9+, standard
library only. All decisions use integers or fractions. Printed decimal
intervals are rounded outwards using integer operations.

A partition d-1 lists the positive entries of the degree sequence minus one.
Vertices in this program are numbered from zero in breadth-first order.
For the proof see minimal-order.tex. No list of optimal trees is supplied.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import accumulate
from math import isqrt
from sys import argv


def require(condition, *details):
    if not condition:
        raise ArithmeticError(details)


def decimal(x, up=False):
    """Outward rounding on the unit interval."""
    a, r = divmod(x.numerator*10**12, x.denominator)
    return "0.%012d" % (a + int(up and r != 0))


@lru_cache(maxsize=None)
def completions(s, r, cap):
    """Number of partitions of s into r positive parts at most cap."""
    if r == 0:
        return int(s == 0)
    if s < r or s > cap*r:
        return 0
    if cap > s-r+1:
        return completions(s, r, s-r+1)
    return completions(s, r, cap-1) + completions(s-cap, r-1, cap)


def parent(parts):
    return [-1, 0] + [j for j, c in enumerate(parts) for _ in range(c)]


def image(p, x):
    """Distance matrix times x, by cuts."""
    s = x.copy()
    for j in range(len(p)-1, 0, -1):
        s[p[j]] += s[j]
    y = [sum(s[1:])]
    for j in range(1, len(p)):
        y.append(y[p[j]] + s[0] - 2*s[j])
    return y


def initial_target(n):
    """A feasible Rayleigh lower bound. The guessed arm count has no logical role."""
    m = isqrt(n//2)+1
    parts = (m-1,) + (1,)*(n-m-1)
    p = parent(parts)
    x = image(p, [1]*n)
    U = sum(x)
    for _ in range(3):
        x = image(p, x)
    y = image(p, x)
    quotient = F(n*sum(a*b for a, b in zip(x, y)), U*sum(a*a for a in x))
    target = min(F(50, 47), quotient-F(1, 10**7))
    require(1 < target < quotient)
    return target


def ratio_bounds(parts, steps=32):
    """Collatz bounds on rho/R at x = D^steps 1."""
    p = parent(parts)
    n = len(p)
    x = [1]*n
    y = image(p, x)
    U = sum(y)
    for _ in range(steps):
        x, y = y, image(p, y)
    ratios = [F(n*b, U*a) for a, b in zip(x, y)]
    return min(ratios), max(ratios)


def extremes(prefix, s, r):
    """Least and greatest suffix in degree majorization order."""
    if not r:
        return prefix, prefix
    a, b = divmod(s, r)
    sparse = prefix + (a+1,)*b + (a,)*(r-b)
    cap = prefix[-1]
    if cap == 1:
        return sparse, sparse
    u, v = divmod(s-r, cap-1)
    dense = prefix + (cap,)*u + ((1+v,) if v else ()) + (1,)*(r-u-int(v > 0))
    return sparse, dense


def variance_bound(n, sparse, dense, t, s):
    """Return a numerator and denominator bounding V/R^2 on a whole branch.

    sparse, dense have the same first t parts and remaining sum s.
    p is the earliest possible parent, q the latest. The dense tree
    minimizes U = sum of all entries of D by degree majorization.
    """
    p, q = parent(dense), parent(sparse)
    k = len(dense)
    r = k-t
    cap = dense[t-1]
    real = [1]*n
    U = 0
    for j in range(n-1, 0, -1):
        a = real[j]
        real[p[j]] += a
        U += 2*a*(n-a)

    # Endpoints of child blocks, inclusive, with the extra root child.
    left = list(accumulate(sparse, initial=1))
    right = list(accumulate(dense, initial=1))
    lower = [1]*n
    upper = [1]*n
    for j in range(k-1, 0, -1):
        if j < t:
            lo = hi = dense[j]
        else:
            b = j-t
            lo = max(1, (s-cap*b+r-b-1)//(r-b))
            hi = min(cap, 1+(s-r)//(b+1))
        # Subtree sizes are nonincreasing in breadth-first order.
        z = right[j+1]+1
        a = left[j]+1
        lower[j] = max(lower[j+1], 1+sum(lower[z-lo:z]))
        upper[j] = min(n//2, 1+sum(upper[a:a+hi]))

    # Bound transmissions relative to the root. A common additive
    # constant has no effect on their variance.
    low = [0]*n
    high = [0]*n
    for j in range(1, n):
        low[j] = max(low[j-1], low[p[j]]+n-2*upper[j])
        high[j] = high[q[j]]+n-2*lower[j]
    C = sum(low)+sum(high)
    S = sum(max(C-2*n*x, 2*n*y-C)**2 for x, y in zip(low, high))
    return S, 4*n*U*U


def classify(n):
    target = initial_target(n)
    cut = target*(target-1)
    A, B = cut.numerator, cut.denominator
    visited = covered = 0
    finalists = {}

    def search(prefix, s, r):
        nonlocal visited, covered
        visited += 1
        t = len(prefix)
        sparse, dense = extremes(prefix, s, r)
        top, bottom = variance_bound(n, sparse, dense, t, s)
        if B*top <= A*bottom:
            covered += completions(s, r, prefix[-1])
        elif sparse == dense:
            covered += 1
            require(dense not in finalists)
            finalists[dense] = ratio_bounds(dense)
        else:
            for a in range((s+r-1)//r, min(prefix[-1], s-r+1)+1):
                search(prefix+(a,), s-a, r-1)

    for k in range(1, n-1):
        for a in range((n-2+k-1)//k, n-k):
            search((a,), n-2-a, k-1)
    expected = sum(completions(n-2, k, n-2) for k in range(1, n-1))
    require(covered == expected, "coverage", n, expected, covered)
    require(bool(finalists), "missing finalist", n)
    winner = max(finalists, key=lambda d: finalists[d][0])
    lo, hi = finalists[winner]
    require(lo > target, "unresolved target", n)
    for d, (_, upper) in finalists.items():
        if d != winner:
            require(upper < lo, "overlap", n, winner, d)
            require(upper < F(50, 47), "other counterexample", n, d)
    m = winner[0]+1
    require(winner == (m-1,)+(1,)*(n-m-1), "not a balanced spider", n, winner)
    require((hi < F(50, 47)) if n < 125 else (lo > F(50, 47)), "unexpected maximum", n)
    print("%3d  %2d %8d %13d %4d   %s  %s" %
          (n, m, visited, covered, len(finalists), decimal(1-1/lo), decimal(1-1/hi, True)),
          flush=True)
    return m, visited, covered, len(finalists), lo, hi


def main(start=3, end=125):
    require(3 <= start <= end <= 125)
    print("  n   m    nodes     sequences  kept   error lower     error upper")
    rows = [classify(n) for n in range(start, end+1)]
    print("Totals: nodes %d, sequences %d, finalists %d" %
          tuple(sum(row[j] for row in rows) for j in (1, 2, 3)))
    print("Consecutive winner ranges:")
    j = start
    for n in range(start, end+1):
        if n == end or rows[n-start][0] != rows[n-start+1][0]:
            print("%3d-%3d  m=%d" % (j, n, rows[n-start][0]))
            j = n+1
    drops = []
    for n, (u, v) in enumerate(zip(rows, rows[1:]), start):
        if u[4] > v[5]:
            drops.append(n)
        else:
            require(u[5] < v[4], "overlapping successive maxima", n)
    print("Strict decreases from n to n+1:", drops)
    print("All integer and rational checks passed.")


if __name__ == "__main__":
    main(*map(int, argv[1:]))

