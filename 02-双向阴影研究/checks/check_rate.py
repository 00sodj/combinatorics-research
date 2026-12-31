"""Finite checks for Rates for linear block weights.

Run python -I -B -S check_rate.py. The moment and excursion calculations
use integers, while the normalized exponential recursion uses floats.
"""
from fractions import Fraction
from math import comb, exp, isclose, lcm, log, sqrt
from statistics import NormalDist


if not __debug__:
    raise SystemExit("Please leave assertions enabled.")


def C(n):
    return comb(2*n, n)


def direct_moment(m, first, last):
    """Count paths and two unnormalized moments of a rescaled integer sum."""
    scale = lcm(*range(first, last+1))
    dist = {0: (1, 0, 0)}
    for t in range(1, 2*last):
        nxt = {}
        j = (t+1)//2
        mass = scale//j if t % 2 and j >= first else 0
        for z, (cnt, one, two) in dist.items():
            for x in (z-1, z+1):
                a, b, c = nxt.get(x, (0, 0, 0))
                inc = mass if x > 0 else -mass
                nxt[x] = (a+cnt, b+one+cnt*inc,
                          c+two+2*one*inc+cnt*inc*inc)
        dist = nxt
    n = 2*m-2*last+1
    moments = [sum(vals[k]*comb(n, (n-x)//2) for x, vals in dist.items())
               for k in range(3)]
    assert moments[:2] == [C(m), 0]
    return Fraction(moments[2], scale*scale*C(m))


def excursion_moment(m, first, last):
    """Split at the last zero strictly before the later observation."""
    scale = lcm(*range(first, last+1))
    total = 0
    central = [C(j) for j in range(m+1)]
    for j in range(first, last+1):
        s = m-j+1
        joint = 0
        for i in range(1, j+1):
            r = m-i+1
            exact, rem = divmod(s*central[s]*central[r-s], r)
            assert rem == 0
            joint += central[i-1]*exact
            if i >= first:
                total += joint*(scale//i)*(scale//j)*(1 if i == j else 2)
        assert joint == central[m]
    return Fraction(total, scale**2*central[m])


def recursion(m, first, last, arg):
    """Independently propagate the conditional law on height states.

    Entries are base probability, exponentially tilted probability, and
    signed first moment. Normalize the tilt only at dyadic boundaries.
    """
    law = {0: (1., 1., 0.)}
    answer = 0.
    edge = 1 << last.bit_length()
    max_ratio, max_remainder = 0., 0.
    for step in range(1, 2*edge):
        nxt = {}
        remaining = 2*m-step+1
        for height, (p, tilt, moment) in law.items():
            for d in (-1, 1):
                prob = (remaining-height*d)/(2*remaining)
                z = height+d
                old = nxt.get(z, (0., 0., 0.))
                nxt[z] = (old[0]+p*prob, old[1]+tilt*prob,
                          old[2]+moment*prob)
        law = nxt
        if step % 2 == 0:
            continue
        j = (step+1)//2
        if j & (j-1) == 0:
            factor = sum(w for p, w, u in law.values())
            answer += log(factor)
            law = {z: (p, w/factor, u) for z, (p, w, u) in law.items()}
            g = sum((w-p)**2/p for p, w, _ in law.values() if p)
            diff = sum(((w-p)-arg*u)**2/p for p, w, u in law.values() if p)
            max_ratio = max(max_ratio, sqrt(g)/abs(arg))
            max_remainder = max(max_remainder, sqrt(diff)/(arg*arg))
        if first <= j <= last:
            for z, (p, w, u) in law.items():
                inc = 1/j if z > 0 else -1/j
                law[z] = (p, w*exp(arg*inc), u+p*inc)
    assert abs(sum(p for p, w, u in law.values())-1) < 1e-12
    return answer, max_ratio, max_remainder


def literal(m, first, last, arg):
    from itertools import combinations
    total = 0.
    for steps in combinations(range(2*m), m):
        up = set(steps)
        height, score = 0, 0.
        for s in range(2*last-1):
            height += 1 if s in up else -1
            j = s//2+1
            if not s % 2 and j >= first:
                score += 1/j if height > 0 else -1/j
        total += exp(arg*score)
    return log(total/C(m))


def check_mgf():
    cases = [(m, i, j) for m in range(4, 49)
             for j in range(1, m//4+1) for i in range(1, j+1)]
    for m in (64, 113, 193, 256, 384):
        for i in (1, 2, m//8, m//4-3):
            cases.append((m, i, m//4))
    g = diff = rem = 0.
    for m, first, last in cases:
        v = direct_moment(m, first, last)
        assert v == excursion_moment(m, first, last)
        h = sum(1/j for j in range(first, last+1))
        assert v <= 4*log(2)*(h+0.25)+2
        for t in (0.02, -0.04):
            value, a, b = recursion(m, first, last, t)
            if m <= 8:
                direct = literal(m, first, last, t)
                assert isclose(value, direct, abs_tol=1e-10)
            g, diff = max(g, a), max(diff, b)
            rem = max(rem, abs(value-v*t*t/2)/((1+h)*abs(t)**3))
    assert g < 10 and diff < 20 and rem < 1
    print("exact harmonic variances", len(cases))
    print("dyadic exponential recursions", 2*len(cases))
    print("observed max normalized L2 terms and log-mgf error",
          round(g, 6), round(diff, 6), round(rem, 6))


if __name__ == "__main__":
    check_mgf()
    normal = NormalDist()
    pure = 2*normal.pdf(normal.inv_cdf(.75))
    mixed = 1.5*(2*log(2)/3)**(1/3)
    assert 0.635 < pure < 0.636
    assert 1.159 < mixed < 1.160
    print("pure limsup bound", pure)
    print("mixed limsup bound", mixed)
    print("PASS")
