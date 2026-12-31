"""Exact checks for Conditioning on a strict majority. Python 3.10+, stdlib.

Keep check_conditioning.py in this directory for the upward-flow helper.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, prod
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Enable Python assertions by removing -O.")
helpers = run_path(str(Path(__file__).with_name("check_conditioning.py")))
primitive = helpers["primitive"]
cut_or_flow = helpers["cut_or_flow"]


def test_vertices():
    count = 0
    for n in range(1, 101):
        h = n // 2 + 1
        for t in range(n + 1):
            count += 1
            accepted = sum(comb(t, k) for k in range(h, t + 1))
            assert 2 * n * accepted <= t * 2 ** t
    print("Exact vertex bounds for", count, "pairs (n,t) through 100 sites.")


def inverse_odds(bias):
    # Integer masses proportional to product probabilities for p_i=1/(1+b_i).
    return [prod(b for j, b in enumerate(bias) if not x >> j & 1)
            for x in range(1 << len(bias))]


def test_layers(bias):
    n = len(bias)

    @lru_cache(maxsize=None)
    def layer(r, k):
        w = inverse_odds(bias[:r])
        z = sum(a for x, a in enumerate(w) if x.bit_count() == k)
        return {x: Q(a, z) for x, a in enumerate(w) if x.bit_count() == k}

    @lru_cache(maxsize=None)
    def edges(r, k):
        assert 0 <= k < r
        if r == 1:
            return {(0, 1): Q(1)}
        b = 1 << (r - 1)
        lo = sum(u for x, u in layer(r, k).items() if x & b)
        hi = sum(u for x, u in layer(r, k + 1).items() if x & b)
        assert 0 <= lo <= hi <= 1
        flow = {}
        if lo:
            flow.update({(x | b, y | b): a * lo for (x, y), a in edges(r - 1, k - 1).items()})
        if hi < 1:
            flow.update({(x, y): a * (1 - hi) for (x, y), a in edges(r - 1, k).items()})
        flow.update({(x, x | b): a * (hi - lo) for x, a in layer(r - 1, k).items()})
        return flow

    for k in range(n):
        left, right = Counter(), Counter()
        for (x, y), a in edges(n, k).items():
            assert a >= 0 and x & y == x
            left[x] += a
            right[y] += a
        assert left == layer(n, k) and right == layer(n, k + 1)


def verify_flow(bias, family, alpha):
    w = inverse_odds(bias)
    z = sum(w[x] for x in family)
    assert 0 < z and sum(alpha) == 1 and min(alpha) >= 0
    coefficients = [a * (1 + b) for a, b in zip(alpha, bias, strict=True)]
    scale = sum(w)
    net = [Q(a, scale) * sum(c for j, c in enumerate(coefficients) if x >> j & 1)
           - (Q(a, z) if x in family else 0) for x, a in enumerate(w)]
    assert cut_or_flow(primitive(net)) is None
    assert Q(z, scale) * sum(coefficients) <= 1
    return Q(z, scale)


def main():
    test_vertices()
    count = 0
    for n in range(1, 10):
        bias = tuple(1 + (j * 7 + n) % 5 for j in range(n))
        test_layers(bias)
        p = [Q(1, b + 1) for b in bias]
        for h in range(1 + n // 2, n + 1):
            family = {x for x in range(1 << n) if x.bit_count() >= h}
            prob = verify_flow(bias, family, [a / sum(p) for a in p])
            assert prob <= sum(p) / n
            count += 1
    print("45 nested layer couplings and", count, "strict thresholds through 9 sites.")

    # A root with seven children, one of which takes a two-out-of-three vote.
    bias = (1, 1, 3, 2, 3, 4, 1, 2, 6)
    p = [Q(1, b + 1) for b in bias]
    q = p[0] * p[1] + p[0] * p[2] + p[1] * p[2] - 2 * p[0] * p[1] * p[2]
    s = q + sum(p[3:])
    family = {x for x in range(512) if
              ((x & 7).bit_count() >= 2) + (x >> 3).bit_count() >= 4}
    alpha = [q * a / (s * sum(p[:3])) for a in p[:3]] + [a / s for a in p[3:]]
    prob = verify_flow(bias, family, alpha)
    print("Tree probability", prob, "and exact leaf weights", *alpha)
    print("PASS. All probability, coupling and upward-flow checks succeeded.")


if __name__ == "__main__":
    main()
