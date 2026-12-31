"""Check the scalar bounds in explicit-constant.tex, using rational arithmetic.

The script verifies the numerical inequalities of the proof, not the
probabilistic argument in arbitrary dimension.  It has no input files.
"""
from fractions import Fraction as Q
from math import isqrt


def z(e):
    return Q(2)**e


def root(x, upper=True):
    """Round sqrt(x) outwards to a rational with denominator 10^9."""
    x = Q(x)
    assert x >= 0
    n = 10**9
    r = isqrt((x*n*n).numerator // (x*n*n).denominator)
    assert Q(r*r, n*n) <= x < Q((r+1)*(r+1), n*n)
    return Q(r+int(upper), n)


def check():
    count = 0

    def bound(section, value, allowed):
        nonlocal count
        if not isinstance(value, (Q, int)) or not isinstance(allowed, (Q, int)):
            raise TypeError((section, type(value), type(allowed)))
        if not Q(0) <= value <= allowed:
            raise ArithmeticError((section, value, allowed))
        count += 1
        return allowed

    r2 = root(2)
    r3 = root(3)
    ratio = 1/root(2, False)
    geometric = 1/(1-ratio)
    quarter = Q(19, 16)
    assert quarter**4 < 2
    g4 = bound(13, 1/(1-1/quarter), 7)
    totalgeom = bound(6, 1+geometric, z(3))

    # Sections 3-4. Available mass, sparseness and grouped left loss.
    bound(3, Q(1,20)+Q(1,3), Q(1,2))
    gamma_floor = z(-10)
    bound(3, gamma_floor, Q(1,16)*Q(1,16)*Q(1,4))
    h0 = Q(37,34)
    sparse = bound(3, (4*r2 + 16*root(6))*h0*root(h0), 64)
    local = bound(3, sparse*Q(40,37), 72)
    denominator = bound(4, 12*r3, z(5))
    tail = bound(4, 4*r2, z(3))
    CT = bound(4, 1+denominator*tail, z(10))
    bound(4, 12*r2, z(5))
    single = bound(4, 8*z(5)+1, z(9))
    CL = bound(4, local*single*2, z(18))

    # Sections 5-6. Density bounds and comparison on a dyadic sublist.
    pi = bound(5, 2*2, z(2))
    bound(5, 8*r2, z(4))
    H = bound(5, max(8, 8*r2*r2, 4*4*r2), z(6))
    mass = bound(5, 8+8*r2, z(5))
    P = bound(5, pi*mass, z(7))
    Pstar = bound(5, pi*H*mass, z(13))
    sum_star = bound(6, Pstar**2*totalgeom, z(29))
    E = bound(6, 2*2*r2, z(3))
    reserve = bound(6, E*P, z(10))
    prefix_E = bound(6, reserve*r2*P, z(18))
    first = bound(6, 4*P, z(9))
    first_q = 4

    # Sections 7-9. Last-zero errors and the differences M_c-M_2c.
    delta = z(-32)
    e0 = z(34)
    bound(7, Q(1,8)+Q(4,37), Q(6,25))
    bound(7, 4, delta*e0)
    bound(7, delta, Q(1,32))
    err = bound(8, 32+32*r2, z(7))
    bound(8, err*root(delta), Q(1,64))
    floor_interval = bound(8, 8*2*64, z(10))
    last_zero = bound(8, 4*8*2, z(6))
    local_q = bound(8, floor_interval*last_zero*2*P, z(24))
    overlap = bound(8, 33+1, z(6))
    small = bound(9, 8*first*e0, z(46))
    large_E = bound(9, 2*reserve/delta, z(43))
    large_Q = bound(9, local_q*root(2/delta), z(41))
    B = bound(9, 35*small+large_E+overlap*large_Q, z(54))
    bound(9, Q(1,50), 1-2*Q(6,25)-Q(1,2))
    bound(9, Q(2,200), Q(1,100))

    # Sections 10-11. Path masses for the ordinary and extended groups.
    direct = bound(10, 8*root(10)*r2, z(6))
    split = bound(10, 3+4*r2, z(4))
    indirect = bound(10, 4*split*root(8), z(8))
    ordinary = bound(10, direct+4*indirect, z(11))
    ext_start = bound(11, 2*denominator*2, z(7))
    ext_point = bound(11, ext_start*(2+4*4), z(12))
    lam = bound(11, ordinary+2*ext_point, z(16))
    bound(11, ext_point, lam)
    pivot0 = z(40)
    bound(11, 128/delta, pivot0)
    bound(11, e0, pivot0)
    s0 = bound(11, first*first_q*CT*pivot0, z(61))
    s1 = bound(11, 2*pivot0*reserve, z(51))
    early_E = bound(11, s1*sum_star*CT, z(90))
    pre_large = bound(11, 2*large_Q*CT, z(52))
    pre_small = bound(11, 2*lam*large_Q*2, z(59))
    pre_wide = bound(11, 2*lam*large_Q*8, z(61))
    pre = bound(11, (pre_large+pre_small+pre_wide)*overlap, z(68))

    # Sections 12-13. Weights at fixed prefixes and after reassembly.
    later = bound(12, 2*P*lam*4, z(26))
    cost_E = bound(12, 4*prefix_E/delta, z(52))
    cost_Q = bound(12, 2*16*8/delta, z(40))
    once = bound(12, cost_E+cost_Q+2, z(54))
    direct_total = bound(12, 8*P*lam, z(26))
    high = bound(13, P*lam*2, z(24))
    before = bound(13, P*lam*(4*r3+4), z(28))
    after = bound(13, 4*before, z(30))
    # (1+x) exp(-x/4) <= 4 for x >= 0, by exp(x/4) >= 1+x/4.
    repeats = bound(13, 4*g4, z(5))
    # v>u: (d/D')^(1/4) <= (8/3)^(1/4) * (d/(2(v-p)))^(1/4).
    bound(13, Q(8,3), 2**4)
    spread = bound(13, 4*2*g4, z(6))
    at_prefix = bound(13, direct_total+high*4+after*repeats, z(37))
    joined = bound(13, after*spread*2, z(37))
    F = bound(13, 42*s0+early_E+pre+later+once*at_prefix+joined, z(100))

    # Sections 14-15. Long intervals, short intervals and their sum.
    first_group = bound(14, first*64*CT*first_q, z(27))
    bound(14, Q(1,70), Q(37,40*64))
    long = bound(14, 70*sum_star*CT, z(46))
    short = bound(14, lam*2, z(17))
    lowR = bound(15, 8*r2, z(4))
    highE = bound(15, 2+3, z(3))
    eta = bound(15, Pstar*P*r2, z(21))
    all_PW = bound(15, P*2*totalgeom, z(11))
    c_small = bound(15, eta*highE*lowR*2*all_PW*2, z(41))
    WL = bound(15, r2*highE, z(4))
    c_big = bound(15, WL*Pstar*totalgeom*2*pi*H, z(29))
    S = bound(15, max(c_small,c_big), z(44))

    K0 = bound(16, F+7*first_group+long+short*S*(1+B), z(120))
    upper = bound(16, CL*(CT+K0*(2+B)), z(194))
    C = z(256)
    small_mass = bound(16, upper/C, z(-62))
    bound(16, small_mass, min(gamma_floor,Q(1,200)))
    bound(16, 40, C)
    print("PASS,", count, "exact numerical comparisons.")
    print("C_T, C_L, B, F, S, K_0 exponents",
          *(int(x).bit_length()-1 for x in (CT,CL,B,F,S,K0)))
    print("For m >= 2^256 ell, total mass moved is at most", small_mass)
    print("Scope: numerical comparisons only. See the proof for arbitrary rank.")


if __name__ == "__main__":
    check()
