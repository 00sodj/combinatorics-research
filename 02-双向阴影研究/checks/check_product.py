"""Exact finite checks for the product lemma in separated-marks.tex.

Use stock Python 3.10 or newer with assertions enabled. Each ternary
coordinate has an integer model. Neither SciPy nor floating point is used.
"""
from itertools import product
from math import prod, factorial
from collections import defaultdict


def rules(r):
    # Insert accepted masks in descending order. Every immediate
    # superset must already have been inserted, and the complement
    # must still be absent. Discard rules with an irrelevant coordinate.
    full = (1 << r)-1
    options = []
    for x in range(full, 0, -1):
        need = sum(1 << (x | 1 << j) for j in range(r) if not x >> j & 1)
        options.append((1 << x, 1 << (full-x), need))

    def dfs(i, f):
        while i < full:
            b, opp, need = options[i]
            i += 1
            if not f & opp and f & need == need:
                yield from dfs(i, f | b)
        if not f:
            return
        if all(any(not f >> x & 1 and f >> (x | 1 << j) & 1
                   for x in range(full) if not x >> j & 1) for j in range(r)):
            yield f
    yield from dfs(0, 0)


def check(den):
    # p_i=1/den[i]. The biased positions come first in a fixed order.
    r, n, D = len(den), 1 << len(den), prod(den)
    rare = sum(q > 2 for q in den)
    assert rare <= 2 and tuple(sorted(den, reverse=True)) == den
    states = []
    mu = [0]*n
    for z in product((-1, 0, 1), repeat=r):
        weight = prod(den[i]-2 for i in range(r) if not z[i])
        if not weight:
            continue
        a = sum(1 << i for i, v in enumerate(z) if v == 1)
        b = sum(1 << i for i, v in enumerate(z) if v == -1)
        states.append((a, b, weight))
        mu[a] += weight
    assert sum(mu) == D
    proj = []
    for A in range(n):
        groups = defaultdict(list)
        for j, (a, b, w) in enumerate(states):
            groups[a & A, b & A].append((j, w))
        # D^2 times the squared L2 norm of E(H|A) is integral.
        proj.append([(g, sum(w for _, w in g)) for g in groups.values()])
    # Average over all orders of the fair variables. Each prefix set
    # before i has |prefix|! (n_fair-1-|prefix|)! orders.
    msk = (1 << rare)-1
    scale = factorial(r-rare)
    terms = []
    for i in range(r):
        if i < rare:
            terms.append([((1 << i)-1, scale)])
        else:
            terms.append([(A, factorial(A.bit_count()-rare)*factorial(r-1-A.bit_count()))
                          for A in range(n) if (A & msk) == msk and not A >> i & 1])
    count = 0
    for f in rules(r):
        bit = [(f >> i) & 1 for i in range(n)]
        H = [bit[a]-bit[b] for a, b, _ in states]
        e = [sum(D*sum(H[j]*w for j, w in g)**2//q for g, q in v) for v in proj]
        c = [sum(w*(e[A | 1 << i]-e[A]) for A, w in terms[i]) for i in range(r)]
        base = sum(a*b for a, b in zip(bit, mu))
        assert min(c) > 0 and sum(c) == 2*D*base*scale
        selfdual = all(bit[x]+bit[n-1-x]==1 for x in range(n))
        for T in range(1, n):
            higher = sum(mu[x]*bit[x | T] for x in range(n))
            slack = 2*D*scale*(higher-base)-sum((den[i]-1)*c[i] for i in range(r) if T >> i & 1)
            equality = T == n-1 and rare == 0 and selfdual
            assert slack >= 0 and (slack == 0) == equality, (den, f, T, slack)
        count += 1
    print("denominators", den, "relevant rules", count, "nonempty forcing sets", n-1)
    return count*(n-1)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    total = 0
    for r in range(2, 6):
        for p, q in ((2, 2), (3, 2), (7, 2), (3, 3), (7, 3), (11, 7)):
            total += check((p, q)+(2,)*(r-2))
    print("Total rule / bias / forcing checks", total)
    print("PASS")

