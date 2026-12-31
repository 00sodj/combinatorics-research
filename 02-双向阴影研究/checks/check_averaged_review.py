"""Independent scalar checks for averaged-audit.md, including the 400000 variant.

Use Python 3.9 or later. No data files or third-party modules are required.
Inequalities involving square roots use rational outward rounding. These checks
verify numerical estimates, not the probabilistic arguments in the manuscripts.
"""
from fractions import Fraction as Q
from math import comb, factorial, isqrt


def lo(x):
    z = Q(x) * 10**30
    return Q(isqrt(z.numerator // z.denominator), 10**15)


def hi(x):
    return lo(x) + Q(1, 10**15)


def check(c):
    tests = []

    def le(a, b, label):
        if isinstance(a, float) or isinstance(b, float):
            raise TypeError("unexpected float")
        if Q(a) > Q(b):
            raise ArithmeticError((label, a, b))
        tests.append(label)

    def lt(a, b, label):
        le(a, b, label)
        if Q(a) == Q(b):
            raise ArithmeticError((label, "not strict"))

    eps = Q(1, c)
    n0 = c - 3
    root = hi(eps)
    f = 1 / (1 - 3 * eps)
    r = Q(1001, 1000)
    t = Q(101, 100)
    h = Q(99, 100)
    z = Q(1, 128)
    log2 = Q(694, 1000)
    le(2, sum(log2**k / factorial(k) for k in range(6)), "log 2")
    lt(10 * log2 + z, 7, "harmonic sum")
    # [L], sections 7-14. These are the places where eps and N' enter.
    le(40, c, "easy range")
    lt(2 * eps + Q(1, 3), Q(1, 2), "pivots")
    lt(1 / (1 - 4 * eps), r, "binomial ratios")
    lt(2 * root / lo(3), Q(1, 5), "short excursions")
    lt(Q(4**9, 3 * comb(18, 9)), Q(9, 5), "central coefficient")
    lt(f * hi(f), "1.02", "zero suffix")
    lt(f * hi(f / h) / h, "1.02", "short return")
    lt(1 / (2 * h * lo(3 * h - Q(2, n0))), ".294", "late return")
    lt(Q(".294") * 4 * Q("1.8") * f * hi(f), "2.13", "last interval")
    lt(1 / lo(Q(3, 100) - Q(2, n0)), "5.8", "middle first central")
    lt(Q("5.8") * 4 * hi(2) * f**2, 34, "middle first")
    lt(1 / lo(Q(3, 2) - Q(2, n0)), ".82", "middle last return")
    lt(2 / lo(Q(3, 100)), "11.6", "middle last tail")
    lt(Q("0.82") * 4 * Q("11.6") * f**2, 39, "middle last")
    lt(Q("3.15") + 73 * root, "3.27", "sparse bridge")
    lt(r, t, "score mass")
    lt(2 * r**2 / 3, 2, "near boundary")
    lt(2 * eps, 1 - h, "far boundary")
    lt(Q("1.5") * Q("3.27") / h, 5, "original loss")
    # Boundary law, forced and early terms.
    lt(2 * r, "2.01", "sum comparison")
    lt(Q("1.8") * r, "1.81", "root comparison")
    lt(4 * Q("2.01") / lo(3) / 2, "2.33", "mass comparison one")
    lt(hi(2) * Q("1.81"), "2.56", "mass comparison two")
    lt(hi(Q("2.33")**2 + Q("2.56")**2), "3.5", "P Lambda")
    lt(h, lo((1 - z) / (1 + z)), "early window")
    lt(Q("2.01") * 128 / h, 260, "early M")
    lt(260 * t, 263, "early T")
    lt(Q("2.01") * 127 * 4, 1022, "small M")
    lt(Q("2.01") * 127 * 2 * t, 520, "small T")
    lt(Q("2.01") * 256 * t, 520, "forced T")
    # First success is tested after reflection. Only the second pays a half.
    lt(".199", Q(1, 5) - 4 * eps * f, "opposite orientation")
    lt(".433", lo(3) / 4, "first return")
    le(9, 128 * (1 - 3 * z), "large s")
    for sigma, b, price in [
        (Q(1), Q(5, 9), 86), (Q(1), Q(".433"), 111),
        (Q(7, 8), Q(".433"), 140),
    ]:
        delta = (r * 4 * hi(7 * z / 2) / 3 /
                 (lo(sigma - 3 * z / 2) + lo(Q(2, 5) - 3 * z / 2)))
        wt = sigma - Q(2, 5) - (z if sigma < 1 else 0)
        lt(delta, ".15", "later zero")
        lt(4 * r / (lo(3 * wt) * b * (Q(".199") - delta)), price, "local")
    lt(111 / lo(6), 86 / hi(3), "p < n")
    lt(7 * r * 86 * hi(32), 3420, "local M sum")
    # The wider prefix cap gives B_(32 R) in the denominator.
    lt(Q("1.5") / (lo(2) - 1), "3.63", "H/B_R")
    lt(2 * Q("3.63") / lo(3), "4.2", "short B sum")
    improved = (c == 400000)
    if not improved and c != 500000:
        raise ValueError(c)
    ratio, price, sm, cm = (
        (Q("1.25"), Q("1.28"), Q("2.6"), Q(".35")) if improved else
        (Q("1.45"), Q("1.48"), Q(3), Q(".4")))
    lt(3 / (lo(33) - 1), ratio, "small R")
    lt(hi(Q(15, 67)) / (7 - hi(7)), ".11", "middle R coefficient")
    for x in (Q(1, 32), Q(1, 4) if improved else Q(1)):
        lt(hi(x) + Q(".11") * (1 / lo(x) + 3 * hi(x)), ratio, "middle R")
    if improved:
        # a_(33R)/a_R <= sqrt((3R+1)/(99R+1)) <= 1/5 for R >= 1.
        le(25 * 4, 100, "tail ratio at R=1")
        le(25 * 3, 99, "tail ratio slope")
        for s in (Q(1, 2), Q(1)):
            le(s + 1 / (4 * s), ratio, "large R")
    lt(hi(Q(256, 255)), "1.002", "mismatch change of law")
    lt(hi(ratio**2 + Q("4.2")**2 / 256), price, "integrated ratio")
    lt(2 * t * Q("1.002") * r * price, sm, "S_M cost")
    lt(hi(64 * 65) / 768, ".085", "long returns")
    lt(Q(".085") * Q("4.02") * t * Q("1.002"), cm, "C_M cost")
    # Auxiliary prefixes and the grouped integral.
    r0 = 1 / (Q(7, 8) - z)
    lt(r0 * hi(18) + hi(r0) / lo(Q(9, 4) - 5 * z), "5.65", "near prefix")
    lt(16 * hi(18) + 8 / lo(3 * (Q(1, 16) - z)), 90, "far prefix")
    lt(1 / lo(3 - 2 * z), ".58", "joint mass")
    lt(Q(".58") * Q("5.65") * r, "3.3", "per n")
    lt(Q("3.5") * Q("5.65"), 20, "per group")
    lt(t * 140 * r * hi(32) * 8, 6500, "prefix first")
    lt(t * 140 * Q("3.3") * 2 * hi(Q(1, 32)) * 9, 1500, "prefix second")
    lt(4 * t * 90 * Q("3.5"), 1280, "above")
    lt(4 * r * hi(z**2 + z) / lo(3), 1, "E- <= P_b")
    lt(Q(1, 2), Q(3, 4) - 2 * z, "D' lower bound")
    le(20 * t * 20, 404, "direct integral")
    lt(r * hi(Q(3, 8)) * Q(9, 8) * 6, 5, "tail density")
    lt(1 + (Q(1, 4) + z) / 4, 2, "log ratio")
    geo = 2 + hi(2)
    lt(200 * geo / 512, 2, "early tail")
    le(20 * 4 * 5, 400, "free continuation")
    lt(2 * hi(Q(2, 3)), 2, "last zero")
    lt((1 + 18 * log2) / 512, ".027", "rho")
    lt(((1 + 18 * log2) * geo + hi(Q(1, 2)) * geo**2 * log2)
       / 512, ".103", "dyadic series")
    lt(Q(".103") + 20 * Q(".027"), ".65", "fixed v")
    le(800 * Q(".65"), 520, "joined paths")
    lt(404 + 2 + 800 * Q(".103"), 490, "integral")
    lt(263 + 490 / h, 758, "T early")
    le(sum([520, 520, 6500, 1500, 1280, 490, 520]), 11330, "T local")
    le(3420 + 1 + 1022, 4443, "M local")
    if improved:
        q0, e0, share = 24437, 1525, Q(".385")
        lt(11330 + (sm + cm) * 4443, q0, "combined Q")
        le(758 + (sm + cm) * 260, e0, "combined E*")
    else:
        q0, e0, share = 27300, 1644, Q(".4")
        le(12000 + (sm + cm) * 4500, q0, "combined Q")
        le(760 + (sm + cm) * 260, e0, "combined E*")
    beta = 5 * eps
    lt(2 * e0 * beta, share / 10, "E1 gain")
    lt((sm + t + e0) * beta, Q(1, 50), "mass moved")
    lt(q0 * beta, (1 - share) / 2, "available Q")
    print(f"PASS c={c}: {len(tests)} rational comparisons")
    print(f"Q: {q0 * beta} < {(1-share)/2}, 2w: {2*e0*beta} < {share/10}")
    print(f"Total mass moved <= {(sm+t+e0)*beta} < 1/50")


if __name__ == "__main__":
    for constant in [500000, 400000]:
        check(constant)
