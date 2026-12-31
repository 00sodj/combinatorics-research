"""Exact independent bridge tests for the shorter cutoff. Requires check_four_pivots.py."""
from fractions import Fraction as F
from math import comb
from itertools import product
from pathlib import Path
from runpy import run_path

helpers = run_path(str(Path(__file__).with_name("check_four_pivots.py")))
bridges = helpers["bridges"]
dominates = helpers["dominates"]
central = helpers["central"]
catalan = helpers["catalan"]


def constants():
    eps, gamma = F(1, 8), F(1, 16)
    def risk(t):
        a, b, c = central(t), central(t+1), central(t+2)
        return F(a*c+(b-2*a)*b+(c-2*b-2*a)*a, central(2*t+2))
    assert risk(141) > eps > F(12466, 100000) > risk(142) > F(12465, 100000)
    print(f"Common return risks at equal sides 141 and 142: {float(risk(141)):.9f}, {float(risk(142)):.9f}.")
    assert 1/(4-F(2, 19)) < F(26, 100)
    assert F(17, 35) >= F(48, 100)
    assert 1-eps/2 == 1-gamma
    for l, r in product(range(1, 4), repeat=2):
        if l+r > 4:
            continue
        for a, b in product([0, 1-F(1, 2*l)], [0, 1-F(1, 2*r)]):
            assert (a*l+b*r)/4 <= (1-eps)*(a+b-a*b)
    for t in (1, 2, 3):
        for e in range(1, t+1):
            s0 = F(1, 4) if t == 1 else 1-eps
            assert s0*central(e)*central(t-e)/4**t/2 >= gamma
    assert (1-F(1, 16))*F(2, 5)/F(48, 100) <= 1-gamma/F(5, 16)
    assert (F(7, 20)-F(3, 4)*F(1, 5))/(1-F(1, 5)) == F(1, 4)
    for a, b in product([0, 1], repeat=2):
        assert (F(26, 100)+eps/2)*(a+b)-a*b/2 <= F(1, 3)
    for t in (2, 3):
        for k in range(t+1):
            n = comb(2*t, t-k)
            bad = 2*comb(2*t-2, t-k-1) if k < t else 0
            assert F(n-bad, n) == F(t*(t-1)+k*k, t*(2*t-1))
    for p in range(2, 101):
        c, d = p+1, p+2
        assert 2*central(p-1)*1*4 >= central(c)-2*central(p)
        assert 2*central(p-1)*2*6 >= central(d)-2*central(c)-2*central(p)
        assert 2*central(p-1)*4*4 >= central(d)-2*central(c)
        assert central(c)*4 >= central(d)
    print("All rational constant checks pass.")


def comparisons():
    plain = extracted = words = 0
    smallest = F(1)
    for p in range(2, 8):
        for u in range(p, p+3):
            for j in range(p, u+1):
                for start in range(p, u+1):
                    forbidden = (1 << u)-(1 << start)
                    plus = [0]*(1 << j)
                    minus = [0]*(1 << j)
                    marker = [0]*(1 << j)
                    bit = 1 << (p-1)
                    for (x, zeros), weight in bridges(u).items():
                        if zeros & forbidden:
                            continue
                        word = x % (1 << j)
                        if x & bit:
                            plus[word] += weight
                            if zeros & bit:
                                marker[word] += weight
                        else:
                            minus[word] += weight
                    assert sum(minus) == sum(plus)
                    for a in range(p):
                        required = (1 << p)-(1 << a)
                        b = [0]*(1 << j)
                        for (x, zeros), weight in bridges(j).items():
                            if zeros & required:
                                b[x] += weight
                        if u == start:
                            bp = [v if k & bit else 0 for k, v in enumerate(b)]
                            bm = [v if not k & bit else 0 for k, v in enumerate(b)]
                            assert dominates(minus, bm), (p, u, j, a)
                            z = F(sum(bp)*central(u-j), sum(plus))
                            assert all(x >= y*central(u-j) for x, y in zip(plus, bp))
                            assert z >= (F(1, 2) if u == p else F(3, 16))
                            plain += 1
                        else:
                            t = u-p+1
                            w = F(sum(marker), sum(plus))
                            assert w >= F(1, 2*t)
                            nb, nm = sum(b), sum(marker)
                            residual = [16*nm*x - nb*y for x, y in zip(b, marker)]
                            assert min(residual) >= 0, (p, u, j, start, a)
                            assert dominates(minus, residual), (p, u, j, start, a)
                            smallest = min(smallest, w)
                            words += len(b)
                            extracted += 1
    print(f"Ordinary comparisons: {plain}; extracted comparisons: {extracted}.")
    print(f"Residual word masses checked: {words}; smallest marked probability: {smallest}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    constants()
    comparisons()
    print("PASS")
