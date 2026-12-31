"""Exact certificate for the five-variable case of Javaheri's cyclic inequality.

Run: python verify_five.py     Python 3.9+, no external libraries.

All proof bounds use integers and fractions. The paper derives the scalar
inequalities and the reduction to three bounded real variables p, y and s.
Here s denotes the standard deviation sigma, distinct from a+b in the paper.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, isqrt


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def root_up(v):
    """An upper bound for the square root of a nonnegative rational number."""
    scale = 10**10
    k = isqrt(scale**2 * v.numerator // v.denominator)
    upper = Q(k+1, scale)
    require(upper**2 > v, "square root enclosure")
    return upper


# lambda=(5-sqrt(5))/2, rho=(sqrt(5)-1)/2, m=1-rho.
LAM = Q("1.381967")
RHO_LO, RHO_HI = Q(".618033"), Q(".618034")
M_LO = 1-RHO_HI
GAMMA1, GAMMA2 = Q(".034745"), Q(".024201")
SHIFT = Q(1, 80)
ROWS = [
    # Left endpoint, right endpoint, a, projection correction c.
    # For p>=1 the code uses a=(1-p)/2. For c=None, c=(1-nu^2)/3.
    (Q(".168"), Q(".220"), Q(0), None),
    (Q(".220"), Q(".240"), SHIFT, Q(".16")),
    (Q(".240"), Q(".260"), SHIFT, Q(".17")),
    (Q(".260"), Q(".280"), SHIFT, Q(".18")),
    (Q(".280"), Q(".300"), SHIFT, Q(".19")),
    (Q(".300"), Q(".320"), SHIFT, Q(".20")),
    (Q(".320"), Q(".330"), SHIFT, Q(".21")),
    (Q(".330"), Q(".365"), SHIFT, Q(".22")),
    (Q(".365"), Q(1), Q(0), None),
    (Q(1), Q("1.832"), None, Q(1, 8)),
]


def check_constants():
    lo, hi = Q("2.236067"), Q("2.236068")
    require(lo**2 < 5 < hi**2, "sqrt(5)")
    require(LAM >= (5-lo)/2 and RHO_LO <= (lo-1)/2 < (hi-1)/2 <= RHO_HI,
            "cycle constants")
    require(LAM**2*(5+2/lo)/324 <= GAMMA1, "first cotangent bound")
    require(LAM**2*(5-2/hi)/324 <= GAMMA2, "second cotangent bound")
    require((1-ROWS[0][0])**2 == (ROWS[-1][1]-1)**2 > LAM/2,
            "coverage in p")
    for row, nxt in zip(ROWS, ROWS[1:]):
        require(row[1] == nxt[0] and row[0] < row[1], "adjacent rows")
    require(ROWS[0][0] > Q(1,6) and 1/(1-LAM/2) < Q(9,5)**2, "r and t")
    require(Q(49,48)**80 > 5, "range of the shifted power")
    require(Q(".416") < Q(5,12) and Q(11,24)*(1-Q(5,12)**2)/3 > Q(1,8),
            "projection correction for p>=1")


def edge_endpoint(row):
    """Bound (1+rt)/[(1+r)^2 eta^kappa] on one row, with t=delta/r."""
    pl, ph, a, _ = row
    if a is None:
        # For r=1, 4*eta=2+2*delta/3 >= 1+delta on [0,1].
        return 1
    stack = [(pl, ph, 0)]
    leaves = 0
    while stack:
        l, h, depth = stack.pop()
        require(depth <= 22, "unresolved edge endpoint interval")
        rlo, rhi = (l+a)/(1-a), (h+a)/(1-a)
        delta = root_up(max(Q(0), 1-2*(1-h)**2/LAM))
        t = delta/rlo
        # The ratio increases with t for fixed r. On this interval t is
        # bounded above by delta/rlo. Use this same value in both factors.
        if t <= 2:
            u = (3-t)/(9+t)
            # -log(eta)=2 atanh(u) <= 2u(1+u^2/[3(1-u^2)]).
            z = 2*rhi/(1+rhi) * 2*u*(1+u*u/(3*(1-u*u)))
            lower = 1-z+z**2/2-z**3/6+z**4/24-z**5/120
            if (1+rlo)**2*lower >= 1+rhi*t:
                leaves += 1
                continue
        mid = (l+h)/2
        stack.extend([(l,mid,depth+1),(mid,h,depth+1)])
    return leaves


def shifted_power(row):
    """Certificate on 0<=T<=5 when a=1/80. Substitute T=y^80."""
    pl, ph, a, c = row
    require(a == SHIFT and ph < 1, "shifted row")
    nu_max = (1-a)*(1-pl)/(1+pl)
    j = -((-80*nu_max)//1)
    v = Q(j,80)
    require(v >= nu_max > 0, "upper exponent")
    # P(y)=(T-1)^2[(1+a-aT)(1+T)^2-c(T-1)^2]
    #      - y^(79-j)(y^j-1)^2(1+T)^2/v^2.
    coeff = [Q(0)]*401
    for i in range(3):
        for k in range(3):
            s = comb(2,i)*comb(2,k)
            coeff[(i+k)*80] += s*((-1)**i*(1+a)-c*(-1)**(i+k))
            coeff[(i+k+1)*80] -= s*(-1)**i*a
            coeff[79+(i-1)*j+k*80] -= s*(-1)**i/v**2
    denom = 80*c.denominator*v.numerator**2
    require(all((u*denom).denominator == 1 for u in coeff), "clear denominators")
    terms = [(i,int(u*denom)) for i,u in enumerate(coeff) if u]
    prefix = 0
    for r in range(401):
        # (1+w)^400 P(1/(1+w)), w>=0.
        reverse = sum(z*comb(400-i,r) for i,z in terms)
        require(reverse >= 0, "coefficient for T<=1")
        # For 0<=w<=1, P(1+w/48) is nonnegative if all partial sums
        # of its coefficients are nonnegative. Multiply by 48^r.
        prefix = 48*prefix + sum(z*comb(i,r) for i,z in terms)
        require(prefix >= 0, "prefix for T>=1")
    return j


@lru_cache(maxsize=2048)
def parameters(row, pl, ph):
    """Outward parameter bounds on a p interval."""
    _, _, a, c = row
    if a is not None:
        alo = ahi = a
        klo, khi = 2*(pl+a)/(1+pl), 2*(ph+a)/(1+ph)
        nulo, nuhi = 1+a-khi, 1+a-klo
        rate = Q(9,50)
        if c is None:
            c = (1-nuhi**2)/3
    else:
        alo, ahi = (1-ph)/2, (1-pl)/2
        klo = khi = Q(1)
        nulo, nuhi = -ahi, -alo
        rate = Q(2,5)
    ell_lo, ell_hi = klo-3*ahi, khi-3*alo
    require(0 <= nulo <= nuhi < 1 and 0 < ell_lo <= ell_hi, "valid interval")
    u2 = max(Q(0), (2-klo)**2 - 8*nulo**2/LAM)
    return alo, ahi, klo, khi, ell_lo, ell_hi, u2, c, rate


@lru_cache(maxsize=4096)
def lower_ab(par, s1, s2):
    """Lower bounds for A and B. S=sigma^2 and R=2+rate*S."""
    alo, ahi, klo, khi, elo, ehi, u2, c, rate = par
    S1, S2 = s1**2, s2**2
    R1, R2 = 2+rate*S1, 2+rate*S2
    B1, B2 = 1+S1*elo/R1, 1+S2*ehi/R2
    require(rate*S2 <= 2, "monotone S/R^2")
    G1 = 1+S1*elo**2/R1**2
    # ell*D-B*D^2-a*S*D^3 =
    # ell^2 [2+(3*rate-(1+a)*ell)*S+rate^2*S^2]/R^3.
    J = 3*rate-(1+ahi)*ehi
    F = 2+min(J*S1,J*S2)+rate**2*S1**2
    first = F*(elo**2/R2**3 if F >= 0 else ehi**2/R1**3)
    A = first+c*B1*G1**2/(S2+(1+B2)**2)
    return A,B1


@lru_cache(maxsize=4096)
def upper_l_lower_psi(par, y1, y2):
    """Upper bound for the cubic coefficient L, lower bound for Psi."""
    alo, ahi, klo, khi, elo, ehi, u2, c, rate = par
    xlo, xhi = 1-RHO_HI*y2**2, 1-RHO_LO*y1**2
    require(klo*Q("1.3819")/6 > max(0,ahi), "positive real part")
    re = khi*LAM/6-min(alo*xlo,alo*xhi)
    u = root_up(Q(9,2)*(re**2+GAMMA1*u2))
    v = root_up(Q(9,2)*(re**2+GAMMA2*u2))
    z = RHO_LO*y1**2
    psi = RHO_LO*(1+z*(2+khi)/(2*(1+khi))
                  + z**2*(2+khi)*(3+2*khi)/(6*(1+khi)**2))
    # L <= (u+v*w)/(1+m*w^2), w=y/sqrt(1-y^2). This expression
    # increases to a unique maximum and decreases thereafter.
    m = M_LO
    def falling(y):
        left = v*(1-(1+m)*y*y)
        return left <= 0 or left**2 <= 4*m**2*u**2*y*y*(1-y*y)
    def endpoint(y):
        return ((1-y*y)*u+y*root_up(1-y*y)*v)/(1-RHO_HI*y*y)
    if falling(y1):
        L = endpoint(y1)
    elif not falling(y2):
        L = endpoint(y2)
    else:
        L = (u+root_up(u*u+v*v/m))/2
    return L,psi


def nonnegative(A, B, L, psi, s1, s2, y1, y2):
    """Check A*s^2-L*s*y+B*psi*y^2 on this rectangle via y/s."""
    C = B*psi
    if 4*A*C >= L*L:
        return True
    if 2*C*y1 >= L*s2:
        return A*s2**2-L*s2*y1+C*y1**2 >= 0
    if 2*C*y2 <= L*s1:
        return A*s1**2-L*s1*y2+C*y2**2 >= 0
    return False


def verify_boxes(row):
    pl,ph,_,_ = row
    stack = [(pl,ph,Q(0),Q(1),Q(0),Q(2),0)]
    leaves = 0
    while stack:
        p1,p2,y1,y2,s1,s2,depth = stack.pop()
        require(depth <= 30, "unresolved box")
        par = parameters(row,p1,p2)
        A,B = lower_ab(par,s1,s2)
        L,psi = upper_l_lower_psi(par,y1,y2)
        if nonnegative(A,B,L,psi,s1,s2,y1,y2):
            leaves += 1
            continue
        # Split the widest of the coordinates 4p, 2y and sigma.
        a,b,c = 4*(p2-p1), 2*(y2-y1), s2-s1
        if a >= max(b,c):
            mid = (p1+p2)/2
            stack.extend([(p1,mid,y1,y2,s1,s2,depth+1),(mid,p2,y1,y2,s1,s2,depth+1)])
        elif b >= c:
            mid = (y1+y2)/2
            stack.extend([(p1,p2,y1,mid,s1,s2,depth+1),(p1,p2,mid,y2,s1,s2,depth+1)])
        else:
            mid = (s1+s2)/2
            stack.extend([(p1,p2,y1,y2,s1,mid,depth+1),(p1,p2,y1,y2,mid,s2,depth+1)])
    return leaves


def verify():
    check_constants()
    total_edge = total_boxes = 0
    print("Row   Power j   Edge intervals    Boxes")
    for i,row in enumerate(ROWS,1):
        j = shifted_power(row) if row[2] == SHIFT else "-"
        nedge = edge_endpoint(row)
        nboxes = verify_boxes(row)
        total_edge += nedge
        total_boxes += nboxes
        print(f"{i:3}   {j!s:>7}   {nedge:14}    {nboxes:5}",flush=True)
    print(f"All {total_edge} edge intervals and {total_boxes} boxes passed.")


if __name__ == "__main__":
    verify()
