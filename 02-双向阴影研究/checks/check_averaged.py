"""Rational checks for averaged-costs.tex. Needs only Python's standard library.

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
ep = F(1, 500000)
N = 500000 - 3
ratio = 1/(1-3*ep)  # m/N' and n/N' where N' >= m-3*ell
tiny = F("1.001")
sqrt2 = u(2)
sqrt3 = u(3)
geo = 2+sqrt2
dmin = 128
fri = F(1, dmin)
score = F("1.01")

# Sections 7--11. Lower bounds on gamma and the wall corrections.
check("07 consecutive errors", 2*ep + F(1, 3), "0.5")
check("08 a9", 1/(3*a(9)), "1.8")
check("08 m/(m-r)", ratio, tiny)
check("08 chance of all short excursions", 2*u(ep)/l(3), "0.2")

# Section 12. Split by s and N'-s. N' >= 499997.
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
check("12 combined sparse factor", F("1.02")+F("2.13")+(34+39)*u(ep), "3.27")

# Section 14. The two uses of the localized defect, with one tail choice.
check("14 tail mass", 2*tiny/2, score)
check("14 density change at m-h-v", u(1/(1-4*ep)), tiny)
check("14 Pr(V<q) coefficient", 2*tiny**2/3, 2)
check("14 far-boundary probability", 2*ep, "0.01")
check("14 cost of loss", 2*F("1.635")*F("1.5")/F("0.99"), 5)


# Updated early reserve and inverse weights.
check("normalization F_b", tiny*2, "2.01")
check("normalization sqrt b", tiny*F("1.8"), "1.81")
check("P_b Lambda_d", u(F("2.33")**2+F("2.56")**2), "3.5")
check("reserve ratio", F("0.99"), l((1-fri)/(1+fri)))
check("reserve M", F("2.01")*128/F("0.99"), 260)
check("reserve T", score*260, 263)
check("small M", F("2.01")*127*4, 1022)
check("small T", F("2.01")*127*2*score, 520)
check("forced T", F("2.01")*256*score, 520)

# The numerical logarithm bound follows by exp(.694)>2 via its first six terms.
from math import factorial
log2 = F("0.694")
check("exp(.694) lower bound", 2, sum(log2**j/factorial(j) for j in range(6)))
check("log(1024)+1/128", 10*log2+fri, 7)

# First-zero estimate for one endpoint. z is indexed by the fraction beta.
alpha = F(2,5)
c = F(1,256)
check("Z(w)", F("0.199"), F("0.2")-4*ep*ratio)
check("first zero retained mass", F("0.433"), l(3)/4)
check("M s at least nine if p >= n", 9, 128*(1-fri-F(1,64)))
for label, beta, bound, coeff in [
    ("M", F(1), F(86), F(1)/F("1.8")),
    ("M", F(1), F(111), F("0.433")),
    ("T", F(7,8), F(140), F("0.433")),
]:
    error = (tiny*F(4,3)*u(fri+F(1,64)+c)
             / (l(beta-c-fri)+l(alpha-c-fri)))
    width = beta-alpha-(0 if label == "M" else fri)
    weight = 2*tiny/l(3*width)
    check(label+" missed-zero probability", error, "0.15")
    check(label+" local coefficient", 2*weight/(coeff*(F("0.199")-error)), bound)
check("M compensation when p < n", 111/l(6), 86/u(3))
check("M local sum", tiny*86*u(96)*7/l(3), 3420)
check("M total", 3420+1022+1, 4500)

# Return mismatch. The H and B_R bounds use the same comparisons as before.
check("H/B_R", F(3,2)/(l(2)-1), "3.63")
check("H B_n/B_R short", F("3.63")*2/l(3), "4.2")
check("H B_n/B_32R low", 3/(l(33)-1), "1.45")
factor = u(F(15,67))/(7-u(7))
check("tail beyond 32R vs first 6R", factor, "0.11")
for z in [F(1,32), F(1)]:
    check("ratio endpoint "+str(z), u(z)+F("0.11")*(1/l(z)+3*u(z)), "1.45")
shift = u(F(256,255))
check("Markov ratio", shift, "1.002")
check("D_n H B_X/B_32R", u(F("1.45")**2+F("4.2")**2/256), "1.48")
check("coefficient on S_M", 2*score*F("1.002")*tiny*F("1.48"), 3)
check("D_n L'_X", u(64*65)/(3*256), "0.085")
check("coefficient on C_M", F("0.085")*F("4.02")*score*F("1.002"), "0.4")

# Marginal for the auxiliary prefix, d an arbitrary integer >=128.
rt = 1/(F(7,8)-fri)
check("lambda near", rt*u(18)+u(rt)/l(F(9,4)-5*fri), "5.65")
check("lambda far", 16*u(18)+4*2/l(3*(F(1,16)-fri)), 90)
check("sqrt(p+n) a_(p+n-1)", 1/l(3-2*fri), "0.58")
check("near individual price", tiny*F("0.58")*F("5.65"), "3.3")
check("near grouped price", F("3.5")*F("5.65"), 20)
check("far below, first part", score*140*tiny*u(96)*8/l(3), 6500)
check("far below, second part", score*140*F("3.3")*2*u(F(2,64))*9, 1500)
check("above", 4*score*90*F("3.5"), 1280)
check("E^- vs P_b", 4*tiny/l(3)*u(fri**2+fri), 1)
check("last success", F(1,2), F(3,4)-2*fri)
check("direct groups", 20*score*20, 404)

# Joining two bridges after the larger direct cutoff.
check("tail density", 2*tiny*u(F(3,8))*F(9,8)*6/2, 5)
check("log argument ratio up to factor 2", 1+F(1,4)*(F(1,4)+fri), 2)
check("early tail cost", 20*10*geo/512, 2)
check("free continuation", 20*4*5, 400)
check("averaged last zero", 2*u(F(2,3)), 2)
rho0 = (1+18*log2)/512
rho_sum = ((1+18*log2)*geo+log2*u(F(1,2))*geo**2)/512
check("rho at cutoff", rho0, "0.027")
check("rho sum at fixed prefix", rho_sum, "0.103")
check("rho sum at fixed terminal v", F("0.103")+20*F("0.027"), "0.65")
check("joined paths", F("0.65")*800, 520)
check("fixed integral", 404+2+F("0.103")*800, 490)
check("T E coefficient", 263+490/F("0.99"), 760)
check("T Q coefficient", 520+520+6500+1500+1280+490+520, 12000)

# Final payment and choice of the weights.
qcost = 12000+F("3.4")*4500
ecost = 760+F("3.4")*260
check("combined Q", qcost, 27300)
check("combined E*", ecost, 1644)
check("movement", (score+3+ecost)*5*ep, F(1,50))
check("available Q", qcost*5*ep, F(3,10))

if __name__ == "__main__":
    import sys
    if "--full" in sys.argv:
        for label, left, right in rows:
            print(f"{label:45s} {float(left):13.8g} <= {float(right):13.8g}")
    print(f"PASS  {len(rows)} rational comparisons")
    print(f"Combined coefficient on Q:  {qcost}")
    print(f"Combined coefficient on E*: {ecost}")
    print("Stated sufficient threshold: 500000")
