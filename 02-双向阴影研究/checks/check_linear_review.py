"""Independent checks of the conditional return identities in linear-bound.tex.

Enumerate zero sets and count the signed excursions on each interval.
This script does not import the author's scalar checks or assume those
conditional return identities in constructing the observed counts.
"""
from collections import Counter
from fractions import Fraction
from math import comb

if not __debug__:
    raise SystemExit("Enable assertions.")


def central(n):
    return comb(2*n, n)


def excursion(n):
    return 2*central(n-1)//n


def return_count(i, w):
    # 4^w times the proposed free first-return probability c_i(w).
    if i == 0:
        return int(w == 0)
    count, remainder = divmod(i*central(i)*central(w-i), w)
    assert not remainder
    return count


def walk_table(m):
    """Literal zero sets, with the number of oriented walks per set."""
    data = Counter()
    for mask in range(1 << (m-1)):
        zeros = [0]+[j for j in range(1, m) if (mask >> (j-1)) & 1]+[m]
        mass = 1
        for s, t in zip(zeros, zeros[1:]):
            mass *= excursion(t-s)
        data[tuple(zeros)] = mass
    assert sum(data.values()) == central(m)
    return data


def audit(m):
    marginal = Counter()
    left = Counter()
    last = Counter()
    for zeros, count in walk_table(m).items():
        first = [min(j for j in zeros if j >= i) for i in range(m+1)]
        previous = [max(j for j in zeros if j <= i) for i in range(m+1)]
        for t in range(1, m+1):
            r = first[t]
            marginal[t, r] += count
            for i in range(t):
                left[t, r, i, first[i]] += count
            for y in range(r):
                last[t, r, y, previous[y]] += count
    mismatch = prefix = 0
    for t in range(1, m+1):
        for r in range(t, m+1):
            denominator = marginal[t, r]
            assert denominator == return_count(t, r)*central(m-r)
            for i in range(t):
                total = 0
                for w in range(i, t):
                    size = return_count(i, w)*return_count(t-w, r-w)*central(m-r)
                    assert size == left[t, r, i, w]
                    total += size
                    if size:
                        # The Markov factor is at most sqrt(r/(r-w)).
                        ratio = Fraction(size*4**w, denominator*return_count(i, w))
                        assert ratio**2 <= Fraction(r, r-w)
                    mismatch += 1
                assert total+left[t, r, i, r] == denominator
            for y in range(r):
                total = 0
                for u in range(min(y, t-1)+1):
                    n, span, j = t-u, r-u, y-u+1
                    middle = excursion(span)
                    for k in range(j, n):
                        middle += excursion(k)*return_count(n-k, span-k)
                    size = central(u)*middle*central(m-r)
                    assert size == last[t, r, y, u]
                    total += size
                    # Bound after dividing by a_u, with no floating point.
                    excess = (Fraction(size*4**u, denominator*central(u))
                              - Fraction(r*4**t, 2*span*t*central(t)))
                    if excess > 0:
                        a = Fraction(central(j-1), 4**(j-1))
                        assert excess**2 <= Fraction(r, span)*a*a
                    prefix += 1
                assert total == denominator
    return mismatch, prefix


def totals():
    m_q = 8233+5+10*6050
    t_fixed = 81+342+800*13
    t_q = 4200+260+144000+960+t_fixed+800*17
    t_e = 1546+Fraction(41, 10)*t_fixed
    assert (m_q, t_q, t_e) == (68738, 173843, Fraction(459203, 10))
    assert m_q <= 69000 and t_q <= 175000 and t_e <= 46000
    q = 175000+(46+16)*69000
    e = 46000+(46+16)*1530
    a = 5*80*(e+46+Fraction(101, 100))
    b = Fraction(5*8*q, 3)
    assert max(a, b, 2**24) <= 60000000
    print("Rounded coefficients Q, E*", q, e)
    print("Two thresholds", a, b)


if __name__ == "__main__":
    results = [audit(m) for m in range(1, 13)]
    print("Ranks 1-12, zero sets", sum(1 << i for i in range(12)))
    print("Conditional first-return rows", sum(a for a, b in results))
    print("Conditional last-zero rows", sum(b for a, b in results))
    totals()
    print("PASS")
