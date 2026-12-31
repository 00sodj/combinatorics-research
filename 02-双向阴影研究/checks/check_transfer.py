"""Exact checks of the two finite examples in bridge-transfer.tex.

Only the Python standard library is used. Direct dynamic programming on
walks cross-checks the displayed formulas. All comparisons are exact.
"""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise SystemExit("Run without -O.")

N = 204
M = N // 2
OBSERVATIONS = (1, 5, 199, 203)
LIFT = 14


def accepted(word):
    a, b, c, d = (word >> i & 1 for i in range(4))
    return bool((a and (c or d)) or (b and c and d))


def law(k, l, length=N, observations=OBSERVATIONS):
    """Uniform bridge law of the tested signs."""
    target = 2*l
    row = {(2*k, 0): 1}
    marks = {t: 1 << i for i, t in enumerate(observations)}
    for t in range(1, length+1):
        nxt = defaultdict(int)
        for (z, word), number in row.items():
            for v in (z-1, z+1):
                if abs(v-target) <= length-t:
                    nxt[v, word | (marks.get(t, 0) if v > 0 else 0)] += number
        row = nxt
    total = comb(length, length//2-k+l)
    assert sum(row.values()) == total
    return [Q(row[target, word], total)
            for word in range(1 << len(observations))]


def block(j, k, l):
    """Uniform probability that the observation at 2*j-1 is positive."""
    t, size = 2*j-1, M-k+l
    return Q(sum(comb(t, u)*comb(N-t, size-u)
                 for u in range(max(0, j-k), min(t, size)+1)), comb(N, size))


def event(mu):
    return sum(mu[w] for w in range(16) if accepted(w))


def four_signs():
    words = range(16)
    for u in words:
        if accepted(u):
            for v in words:
                if u & v == u:
                    assert accepted(v)
                if accepted(v):
                    assert u & v
    low = law(0, 0)
    p = event(low)
    q = event(law(LIFT, 0))
    assert q == event(law(0, LIFT))

    H = [Q(v, 5) if v < 3 else Q(1) for v in range(6)]
    p_formula = sum(
        comb(5, u)*comb(5, v)*comb(194, 97-u+v)
        * (Q(u, 5)*H[v] + Q(5-u, 5)*(u >= 3 and v >= 3)*Q(v, 5))
        for u in range(6) for v in range(6)
    ) / comb(204, 102)
    q_formula = sum(comb(5, v)*comb(199, 83+v)*H[v]
                    for v in range(6)) / comb(204, 88)
    h = Q(sum(comb(101, u)*comb(103, 88-u)
              for u in range(37, 89)), comb(204, 88))
    assert p == p_formula == Q(5338000425, 13863200078) > Q(3850, 10000)
    assert q == q_formula == Q(9084532, 12079095) < Q(7521, 10000)
    assert h == block(51, LIFT, 0) > Q(9773, 10000)
    assert 2*p*h > q
    for j in range(1, M+1):
        assert block(j, 0, 0) == Q(1, 2)
        worst = max(block(j, LIFT, 0), block(j, 0, LIFT))
        assert worst >= h and 2*p*worst > q

    def conditional(predicate, given):
        num = sum(low[w] for w in words if given(w) and predicate(w))
        den = sum(low[w] for w in words if given(w))
        return num / den

    g10 = conditional(accepted, lambda w: w & 5 == 1)
    g01 = conditional(accepted, lambda w: w & 5 == 4)
    first = g10 + (1-g10-g01)*conditional(lambda w: w & 4, lambda w: w & 1)
    third = g01
    empty = 1-first-third
    assert g10+g01 <= 1 and first+third == 2*p
    assert min(empty, first, third) > 0
    # On all genuinely mixed lifts signs 1 and 4 are both forced.
    # The two axes remain. Above depth 2 each is an OR of its two
    # unforced end signs, so a single binomial sum suffices by reversal.
    for k in range(1, M+1):
        if k <= 2:
            left, right = event(law(k, 0)), event(law(0, k))
        else:
            left = right = sum(comb(5, v)*comb(199, 97-k+v)*H[v]
                               for v in range(max(0, k-97), 6)) / comb(204, M-k)
        assert left >= first*block(1, k, 0)+third*block(100, k, 0)
        assert right >= first*block(1, 0, k)+third*block(100, 0, k)
    print("Low probability =", p)
    print("Both axis probabilities =", q)
    print("Minimum of the larger axis probabilities among 102 blocks =", h)
    print("Mixture weights at blocks 0, 1, 100 =", empty, first, third)
    print("The two-block projection passes all lifts.")


def three_signs():
    def totals(k, l):
        mu = law(k, l, 18, (1, 9, 17))
        n = comb(18, 9-k+l)
        f = n*sum(mu[w] for w in range(8) if w & 2 and w & 5)
        m = n*sum(mu[w]*((w & 1)+((w >> 2) & 1)) for w in range(8))/2
        center = n*sum(mu[w] for w in range(8) if w & 2)
        return f, m, center

    f0, m0, center0 = totals(0, 0)
    assert (f0, m0, center0) == (20325, 24310, 24310)
    c = f0/m0
    assert c == Q(4065, 4862)
    for k in range(10):
        for l in range(10):
            f, m, center = totals(k, l)
            assert f >= c*center
            if not k*l:
                assert f >= c*m
            if 1 <= k <= 4 and not l:
                assert f == (29817, 26496, 17346, 8442)[k-1]
                assert m == (34034, 25636, 15470, 7378)[k-1]
    f, m, _ = totals(1, 1)
    assert f == 40186 < 40650 == c*m
    print("Three signs: both axes pass but the (1, 1) lift fails by", c*m-f)
    print("The center comparison passes all 100 lifts.")


if __name__ == "__main__":
    four_signs()
    three_signs()
    print("All exact checks passed.")
