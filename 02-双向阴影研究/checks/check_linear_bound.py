"""Rational checks for linear-bound.tex. Needs only Python's standard library.

The checks bound fixed scalar expressions, including roots via integer square
root. They do not enumerate sign rules and they do not prove the event inclusions,
measure disintegrations or uniform estimates used in the text.
"""
from fractions import Fraction as F
from math import comb, isqrt

SCALE = 10 ** 14
rows = []


def lower_sqrt(q):
    value = F(q)
    return F(isqrt(value.numerator * SCALE**2 // value.denominator), SCALE)


def upper_sqrt(q):
    return lower_sqrt(q) + F(1, SCALE)


def check(label, lhs, rhs):
    """Require a non-strict bound between rational numbers, never binary floats."""
    assert not isinstance(lhs, float) and not isinstance(rhs, float)
    left, right = F(lhs), F(rhs)
    if left > right:
        raise AssertionError(f"{label}: {float(left):.12g} > {float(right):.12g}")
    rows.append((label, left, right))


def a(n):
    return F(comb(2*n, n), 4**n)


u = upper_sqrt
l = lower_sqrt
ep = F(1, 2**24)
N = 2**24 - 3
ratio = 1/(1-3*ep)  # m/N' and n/N' where N' >= m-3*ell
tiny = F("1.001")
sqrt2 = u(2)
sqrt3 = u(3)
geo = 2+sqrt2
dmin = 512
fri = F(1, dmin)
score = F("1.01")

# Sections 7--11. Lower bounds on gamma and the wall corrections.
check("07 consecutive errors", 2*ep + F(1, 3), "0.5")
check("08 a9", 1/(3*a(9)), "1.8")
check("08 m/(m-r)", ratio, tiny)
check("08 chance of all short excursions", 2*u(ep)/l(3), "0.2")

# Section 12. Split by s and N'-s. N' >= N > 16 million.
r99 = F(99, 100)
check("12 zero-length suffix", u(ratio)*ratio, "1.02")
check("12 small s", u(ratio/r99)*ratio/r99, "1.02")
check("12 e_s N'^(3/2) for s >= .99N'", 1/(2*r99*l(3*r99-F(2,N))), "0.294")
check("12 last interval", F("0.294")*4*F("1.8")*ratio*u(ratio), "2.13")
check("12 a_floor(N'/100)", 1/l(F(3,100)-F(2,N)), "5.8")
check("12 middle, first side", F("5.8")*u(2*ratio)*4*ratio*u(ratio), 34)
check("12 e_s N'^(3/2) for s >= .5N'", 1/l(F(3,2)-F(2,N)), "0.82")
check("12 tail sum of a_v/(v+1)", 2/l(F(3,100)), "11.6")
check("12 middle, second side", F("0.82")*4*F("11.6")*ratio**2, 39)
check("12 combined sparse factor", F("1.02")+F("2.13")+(34+39)*u(ep), "3.2")

# Section 14. The two uses of the localized defect, with one tail choice.
check("14 tail mass", 2*tiny/2, score)
check("14 density change at m-h-v", u(1/(1-4*ep)), tiny)
check("14 Pr(V<q) coefficient", 2*tiny**2/3, 2)
check("14 far-boundary probability", 2*ep, "0.01")
check("14 cost of loss", 2*F("1.6")*F("1.5")/F("0.99"), 5)

# Sections 15--17. Normalized right boundary probabilities.
check("15 envelope of F_b", 2*tiny, "2.01")
check("15 convolution upper", F("1.8")*tiny, "1.81")
check("15 P_b vs d/sqrt(p)", 2*F("2.01")/l(3), "2.33")
check("15 P_b vs sqrt(d)", F("1.81")*sqrt2, "2.56")
check("15 P_b Lambda_d", u(F("2.33")**2+F("2.56")**2), "3.5")
check("16 ratio before p", F("0.99"), l((1-fri)/(1-fri+F(1,320)+fri)))
check("16 E^- first A entries", F("0.49"), F("0.99")/2)
check("16 early reserve M", F("2.33")*320/F("0.49"), 1530)
check("16 early reserve T", score*1530, 1546)
check("17 small groups M", F("2.01")*1024*4, 8233)
check("17 small groups T", F("2.01")*1024*2*score, 4200)

# Sections 18--19. Local two successes and last zero.
check("18 Z(w)", F("0.199"), F("0.2")-4*ep*ratio)
check("18 first-zero cap", 1/(2*l(2)), l(3)/4)
check("19 zero interval c-tau", F(1,128)+fri, F(5,512))
check("19 chance of missing the interval",
      tiny*F(2,3)*u(F(5,512)/(F(2,5)-fri)), "0.105")
check("19 retained probability", F(1,121),
      (F("0.199")-F("0.105"))/(8*sqrt2))
check("19 averaged last zero", tiny*2/l(3*(F(19,40)-fri)), "1.69")
check("19 X-local", F("1.69")*121, 205)
check("19 normalized X", F("2.33")*205*u(160), 6050)
check("19 forced M", F("2.01")*2, 5)
check("19 dyadic range ratio", F(7,8)*1024, 2**10-1)
check("19 M total", 8233+5+10*6050, 69000)

# Sections 20--22. The Markov ratio and the truncated free-return masses.
check("20 forced T", F("2.01")*128*score, 260)
check("20 ratio of Markov laws", u(F(64,63)), "1.009")
check("21 H/B general", F(3,2)/(l(2)-1), "3.63")
check("21 H/B low R", F(19,16)/(l(2)-1)/l(F(15,8)), "2.10")
check("21 B_n short", F("3.63")*2/l(3), "4.2")
check("21 B_n long small R", F("2.10")*2, "4.25")
for q in [F(3,8), F(1)]:
    check("21 B_n long endpoint "+str(q),
          u(q) + u(F(3,5))/(l(2)-1)*(1/l(q)+u(q)/2), "4.25")
check("22 D_d H ratio", u(F("4.25")**2+F("4.2")**2/64), "4.3")
check("22 return term", F("1.81")*sqrt2*F("4.3"), "11.1")
check("22 sum of K sqrt(d)", geo/l(3-2*fri), 2)
check("22 sum against S_M", score*F("1.009")*F("11.1")*2*2, 46)
check("22 D_d L'_X", u(1+F(4,9*64)), "1.004")
check("22 sum against C_M", score*F("1.009")*F("1.004")*F("4.02")*(2+geo/2), 16)

# Sections 23--25. Marginal of the auxiliary prefix and integration.
check("23 near ratio r/N'", 1/(F(7,8)-fri), "1.146")
check("23 a_(j-1) near", 1/l(F(9,4)-5*fri), "0.67")
check("23 near lambda", F("1.146")*u(18)+u("1.146")*F("0.67"), "5.6")
check("23 a_(j-1) far", 2/l(3*(F(1,16)-fri)), "4.7")
check("23 far lambda", 16*u(18)+4*F("4.7"), 90)
check("24 near product", F("5.6")*F("3.5"), 20)
check("24 j < d/128", score*20*205*2, 8282)
check("24 below p", score*6050+8282, 14400)
check("24 above p", 3*score*90*F("3.5"), 960)
check("25 E^- vs P_b", 4*tiny/l(3)*u(F(1,320**2)+F(1,320)), 1)
check("25 fixed E coefficient", 4/F("0.99"), "4.1")
check("25 L-u lower fraction", F(1,2), F(3,4)-2*fri)
check("25 direct choices", 4*20*score, 81)

# Sections 26--28. The logarithmic factor and last geometric sum.
check("26 tail density", 2*tiny*u(F(3,8))*F(9,8)*6/2, 5)
check("26 tail beyond L", 20*10*geo/2, 342)
check("26 log argument ratio up to factor 2", 1+F(1,4)*(F(1,8)+fri), 2)
check("26 continuation factor", 20*4*5, 400)
check("27 zero average", 2*u(F(2,3)), 2)
# exp(3/4) >= 1+3/4+(3/4)^2/2 > 2.
check("27 maximum of (1+log x)/x^(1/4)", 4/(1+F(3,4)+F(9,32)), 2)
geo4 = 1/(1-u(u(F(1,2))))
check("27 coefficient at fixed D'", 2*geo4, 13)
check("27 coefficient at fixed v", 2*u(u(F(8,3)))*geo4, 17)
fixed = 81+342+800*13
check("28 fixed contribution", fixed, 10823)
check("28 T on Q", 4200+260+144960+fixed+800*17, 175000)
check("28 T on E", 1546+F("4.1")*fixed, 46000)
qcost = 175000+62*69000
ecost = 46000+62*1530
check("28 combined coefficient on Q", qcost, 4453000)
check("28 combined coefficient on E", ecost, 140860)
check("28 total mass compared to 1/80", (score+46+ecost)*5/60000000, F(1,80))
check("28 total Q cost compared to 3/8", F(qcost*5,60000000), F(3,8))
check("28 preliminary epsilon", F(1,60000000), ep)


if __name__ == "__main__":
    import sys
    if "--full" in sys.argv:
        for label, left, right in rows:
            print(f"{label:45s} {float(left):13.8g} <= {float(right):13.8g}")
    print(f"PASS  {len(rows)} rational comparisons")
    print(f"Required threshold from mass: {float((score+46+ecost)*5*80):.1f}")
    print(f"Required threshold from Q:    {F(qcost*5*8, 3)}")
    print("Stated sufficient threshold: 60000000")
