"""Exact checks for shadow-frontier.tex. No external dependencies.

Run with python check_frontier.py. All steps are deterministic. The family
at (27,13) is enumerated by intersection counts with four labelled parts,
independently of the displayed formula for its shadows.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
import sys

if not __debug__:
    sys.exit("Run without -O so the checks remain active.")


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def profiles(n, r):
    def count(j, k):
        return sum(choose(2*j-1, q)*choose(n-2*j+1, r-k-q)
                   for q in range(max(0, j-k), r-k+1))
    rows = {j: tuple(count(j, k) for k in range(r+1))
            for j in range(1, r+1)}
    rows[r+1] = (0,)*(r+1)
    return rows


def prices(n, r):
    # Use the closed form, independently of the step-by-step recurrence.
    from math import factorial as f
    return [F(0)] + [
        F((n-2*r)*f(r+k-1)*f(n-r-k-1), f(r)*f(n-r-1))
        for k in range(1, r+1)
    ]


def check_profiles():
    tests = grid = rows = 0
    for n in range(2, 51):
        for r in range(1, n//2+1):
            grid += 1
            c = profiles(n, r)
            t = n-2*r
            if t == 0:
                for j in range(1, r+1):
                    assert c[j][0] == c[r][0] == comb(n, r)//2
                    assert all(c[j][k] >= c[r][k] for k in range(1, r+1))
                continue
            b = prices(n, r)
            assert all(x > 0 for x in b[1:])
            assert b[1]*(n-r-1) == t
            for k in range(1, r):
                assert b[k+1]*(n-r-k-1) == b[k]*(r+k)
            for j in range(1, r+1):
                rows += 1
                d = [x-y for x, y in zip(c[j], c[j+1])]
                a = comb(n-2*j-1, r-j)
                rho = F(r-j, n-r-j)
                u = [choose(2*j-1, j-k) for k in range(r+2)]
                alpha = [x*F(n-r-k, n-r-j) for k, x in enumerate(b)]+[F(0)]
                assert d[j] == a > 0 and not any(d[j+1:])
                assert d[0] > 0
                assert F(d[1], d[0]) == 1+F(2*(r-j), (j+1)*t)
                for k in range(r+1):
                    assert d[k] == a*(u[k]-rho*u[k+1])
                    if k:
                        assert b[k]*d[k] == a*(alpha[k]*u[k]-alpha[k+1]*u[k+1])
                        tests += 1
                assert sum(x*y for x, y in zip(b, c[j])) == c[j][0]
    print(f"n <= 50: {grid} parameter pairs, {rows} strict-case rows, "
          f"{tests} telescoping terms passed.")


def check_example():
    # Four-part orbits under permutations within X, Y, B and Z minus B.
    cap = (5, 6, 7, 9)
    n, r = sum(cap), 13
    all_types = list(product(*(range(d+1) for d in cap)))

    def member(t):
        x, y, b, z = t
        if sum(t) != r or b == 7:
            return False
        if x+y >= 6:
            return not (x == 0 and y == 6)
        return x == 5 and y == 0 and b+z == 8

    old = [t for t in all_types if member(t)]
    for t, v in product(old, repeat=2):
        assert any(x+y > c for x, y, c in zip(t, v, cap))
    print(f"Example: {len(old)} top-layer types, all pairs intersect.")
    p = [0]*(r+1)
    for t in all_types:
        if sum(t) <= r and any(all(x <= y for x, y in zip(t, v)) for v in old):
            p[r-sum(t)] += prod(comb(c, x) for x, c in zip(t, cap))
    print("Direct shadow profile:", tuple(p))
    c = profiles(n, r)
    assert p[0] == 8755980 == c[6][0]+960
    assert p[1] == 10822695 and p[6] == comb(n, 7)-1
    for k in range(1, r+1):
        assert p[k] == c[6][k]-choose(11, 6-k)+12861*choose(5, k)

    weights = {5: 27, 6: 2966, 7: 10}
    denom = sum(weights.values())
    gaps = [denom*pk-sum(w*c[j][k] for j, w in weights.items())
            for k, pk in enumerate(p)]
    assert gaps == [0, 179828649, 373526010, 380001765, 191681490,
                    38588550, 31317]+[0]*7
    print(f"Three-point certificate with denominator {denom}:", weights)
    print("Scaled gaps:", tuple(gaps))

    assert all(v[0] != p[0] for v in c.values())
    feasible = []
    pairs = 0
    for i, j in combinations(c, 2):
        pairs += 1
        a, b = c[i], c[j]
        if not b[0] <= p[0] <= a[0]:
            continue
        w = F(p[0]-b[0], a[0]-b[0])
        avg = tuple(w*x+(1-w)*y for x, y in zip(a, b))
        assert avg[0] == p[0]
        assert any(x > y for x, y in zip(avg, p)), (i, j)
        if avg[6] <= p[6]:
            feasible.append((avg[1], i, j))
    best = min(feasible)
    assert best == (F(227324092, 21), 5, 7)
    assert best[0]-p[1] == F(47497, 21)
    print(f"All {pairs} pairs excluded. Of these, {len(feasible)} match the size "
          "and obey the depth-six bound.")
    print(f"Their best first shadow is {best[0]} at {best[1:]}, "
          f"exceeding the target by {best[0]-p[1]}.")


if __name__ == "__main__":
    check_profiles()
    check_example()
    print("All finite checks passed.")

