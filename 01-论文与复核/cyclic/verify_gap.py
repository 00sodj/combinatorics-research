"""Exact algebra checks for 'The dimension gap in Javaheri's cyclic inequality'.

Run: python verify_gap.py     Requires Python 3.9+ and no external packages.

The mathematical argument is in the accompanying paper. This program checks the
specific witnesses, polynomial identities and numerical bounds, without floats.
It does not attempt to formalize the entire analytic proof.
"""
from fractions import Fraction as Q
from math import comb, isqrt


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


class Polynomial(dict):
    """Sparse bivariate polynomials over the rationals, with exponent pairs as keys."""

    def __init__(self, value=0):
        if isinstance(value, dict):
            super().__init__((k, Q(v)) for k, v in value.items() if v)
        else:
            super().__init__({(0, 0): Q(value)} if value else {})

    def __add__(self, other):
        out = dict(self)
        for k, v in Polynomial(other).items():
            out[k] = out.get(k, 0) + v
        return Polynomial(out)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({k: -v for k, v in self.items()})

    def __sub__(self, other):
        return self + (-Polynomial(other))

    def __rsub__(self, other):
        return Polynomial(other) - self

    def __mul__(self, other):
        out = {}
        for (i, j), a in self.items():
            for (k, l), b in Polynomial(other).items():
                key = i + k, j + l
                out[key] = out.get(key, 0) + a * b
        return Polynomial(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        require(isinstance(n, int) and n >= 0, "nonnegative polynomial exponent")
        result = Polynomial(1)
        for _ in range(n):
            result = result * self
        return result


X = Polynomial({(1, 0): 1})
Y = Polynomial({(0, 1): 1})


def identical(lhs, rhs, label):
    delta = Polynomial(lhs) - Polynomial(rhs)
    require(not delta, f"{label} failed, difference {delta}")


def witness(a, b, vector, excess):
    require((a + b + 1) % 2 == 0, "integer central exponent")
    c = (a + b + 1) // 2
    cyclic = sum(x**a * y**b for x, y in zip(vector, vector[1:] + vector[:1]))
    lhs, rhs = sum(vector) * cyclic, sum(x**c for x in vector) ** 2
    require(lhs - rhs == excess > 0, "cyclic counterexample")
    print(f"  (a,b)=({a},{b}), x={vector}: {lhs} - {rhs} = {excess}")


def check_low_dimensions():
    print("Exact witnesses")
    witness(6, 1, (6, 5, 5), 364)
    witness(4, 1, (10, 9, 7, 7), 327)
    witness(2, 9, (5, 6, 7), 31_951_886)
    require(4 * 2 * 9 < (2 + 9 - 1) ** 2 < 6 * 2 * 9, "strict threshold")
    a, b = X, Y
    s, c = a + b, (1 + a + b) * Q(1, 2)
    identical((1 + a - b) ** 2 + (1 - a + b) ** 2 - (1 + s) ** 2,
              (s - 1) ** 2 - 8 * a * b, "two-variable test")
    # F(t)=2+2e^(at)+2e^(bt)+e^t+e^((1+a)t)+e^((1+b)t)
    #      -4-4e^(ct)-e^(2ct).  The k-th derivative at t=0 is a power sum.
    terms = [(-2, Polynomial(0)), (2, a), (2, b), (1, Polynomial(1)),
             (1, 1 + a), (1, 1 + b), (-4, c), (-1, 2 * c)]
    B = 6 * a * b - (s - 1) ** 2
    expected = [0, 0, -B, ((s - 1) ** 2 - (3 * s + 2) * B) * Q(1, 2)]
    for k, target in enumerate(expected):
        identical(sum(m * z**k for m, z in terms), target, f"F derivative {k}")
    q = Q(26, 25)
    require(q**-10 > Q(".675") and q**35 > Q("3.946") and q**-25 > Q(".375"),
            "lower bound in the strict region")
    require(q**23 < Q("2.465") and q**-23 < Q(".406"), "upper bound in the region")
    require(3 * (Q(".675") + Q("3.946") + Q(".375")) == Q("14.988") >
            (1 + Q("2.465") + Q(".406")) ** 2 == Q("14.984641"), "rational gap")
    require(Q(56, 81) == 4 * Q(7, 2) / (1 + Q(7, 2)) ** 2 < Q(44, 45) ** 2,
            "ratio strip at s=45")
    print("  Two-variable identity, all Taylor coefficients and unbounded region: OK")


def fall(z, k):
    result = Polynomial(1)
    for i in range(k):
        result *= z - i
    return result


def root_upper(value, digits=9):
    """Outward rational square-root enclosure, with no floating-point operations."""
    value = Q(value)
    scale = 10**digits
    k = isqrt((scale**2 * value.numerator) // value.denominator)
    require(Q(k, scale)**2 <= value < Q(k + 1, scale)**2, "root enclosure")
    return Q(k + 1, scale)


def check_scalar():
    # Divide the edge by (y-x)^2 and use x=1, y=1+h.
    # For the proposed bound, M=1+theta*((1+h)^(1+r)-1).
    # Expand the cubic and quartic coefficients polynomially in r and t=delta/r.
    r,t = X,Y
    d = r*t
    theta = Q(1,2)+t*Q(1,6)
    edge3 = -d*Q(1,3)
    edge4 = d*(2+d)*Q(1,12)
    ratio3 = r-2*r*theta
    ratio4 = r*(7*r-4)*Q(1,12)-3*r*r*theta+r*(1+3*r)*theta**2
    identical(edge3,ratio3,"matched cubic")
    identical(edge4-ratio4,r*(3*(1+2*r)-t**2)*Q(1,36),"edge quartic")
    for order,target in [(3,edge3),(4,edge4)]:
        identical(-2*fall(1-d,order), (6 if order==3 else 24)*(1-d**2)*target,
                  "edge Taylor formula")
    require(2 < Q(17,12)**2 and 1-Q(1,4)>root_upper(Q(1,2)), "range n>=6")
    require((5-4*Q(56,81))**2 < 5 and Q(56,81)<Q(5,6)**2, "range n=4")
    require(3*(1+Q(2,6)) > Q(9,5)**2, "strict edge curvature")
    require(1+Q(1,3)+Q(1,18)>Q(72,53), "exponential comparison")
    identical((1+r)*(1+r*Q(1,3))-1-Q(17,12)*r,r*(4*r-1)*Q(1,12),
              "endpoint n>=6")
    identical((1+r)*(1+r*Q(1,2))-Q(19,20)*(1+Q(9,5)*r),
              Q(1,20)-Q(21,100)*r+Q(1,2)*r*r,"endpoint n=4")
    require(Q(21,100)**2 < Q(1,10), "n=4 endpoint discriminant")
    identical(3*(X-Y)*(X**2+Y**2),2*(X**3-Y**3)+(X-Y)**3,
              "discrete telescoping")
    identical((X-Y)**3,X**3-3*Y*X**2+3*X*Y**2-Y**3,"centered cubic")
    # Local weighted Jensen argument used in dimension four.
    s=X
    z=1+s*Q(1,2)
    identical(Q(4,3)*z*(1+s)**2-z*z*(1+s)-Q(61,25)*s,
              Q(1,3)-Q(83,75)*s+Q(17,12)*s**2+Q(5,12)*s**3,
              "dimension four cubic")
    require(Q(83,75)**2<4*Q(1,3)*Q(17,12), "dimension four quadratic")
    require(Q(80,57)*Q(56,81)<1, "dimension four slack")
    print("Power comparison, antiderivative and dimension four: OK")


def check_large():
    # pi < 22/7, sin(theta) <= theta, cos(theta) >= 1-theta^2/2.
    theta=Q(22,7*14)
    require(4*theta**2 < Q(2,9),"lambda ceiling")
    require(1-1/(4*(1-theta**2/2)**2)>Q(".73"),"Fourier gap")
    require(4*theta**2*(14-3+(2*root_upper(2)+1)**2)<8*Q(".73"),
            "n>=14 final bound")
    # Expand the multiplier norm after using t^2 <= 1-8q^2/lambda.
    # Multiply both expressions by lambda*x, then equate coefficients of q.
    l,x=X,Y
    identical(l*l+l*(4*x-l),4*l*x,"multiplier constant")
    identical(36*x**4-8*(4*x-l),4*x*(9*x**3-8)+8*l,"multiplier quadratic")
    print("All large-dimensional bounds (n >= 14): OK")


def atan_interval(den):
    z = Q(1,den)
    values = [(-1)**k * z**(2*k+1)/(2*k+1) for k in range(9)]
    return sum(values[:-1]),sum(values)


def check_pi():
    # Machin's identity. These alternating series enclose both arctangents.
    lo1,hi1=atan_interval(5)
    lo2,hi2=atan_interval(239)
    lo=Q("3.1415926")
    hi=Q("3.1415927")
    require(lo<16*lo1-4*hi2<16*hi1-4*lo2<hi,"pi interval")
    return lo,hi


def trig_enclosures(n):
    from math import factorial
    lo,hi=check_pi()
    sine,cosine={},{}
    scale=10**8
    def evaluate(s,offset):
        # x in [0,pi/2]. Remainders have alternating signs from term 1.
        return sum((-1)**j*s**(2*j+offset)/factorial(2*j+offset)
                   for j in range(10)),(-1)**10*s**(20+offset)/factorial(20+offset)
    def interval(a,b,offset):
        low=evaluate(a,offset)[0]
        high=sum(evaluate(b,offset))
        return Q((low*scale)//1,scale),Q((high*scale)//1+1,scale)
    for j in range(1,n//2+1):
        if 2*j==n:
            sine[j]=(Q(1),Q(1));cosine[j]=(Q(0),Q(0))
        else:
            sine[j]=interval(j*lo/n,j*hi/n,1)
            cosine[j]=interval(j*hi/n,j*lo/n,0)
    return sine,cosine


def coefficients(n,mode):
    """Upper bounds on the absolute Fourier coefficients grouped by unsigned mode."""
    from collections import defaultdict
    from itertools import product
    sin,cos=trig_enclosures(n)
    sl,su=sin[1]
    m={1:(Q(1),Q(1))}
    cot={}
    for i,(lb,ub) in sin.items():
        if i!=1:
            m[i]=((sl/ub)**2,(su/lb)**2)
        a,b=cos[i]
        cot[i]=(a/ub,b/lb)
        cot[n-i]=(-b/lb,-a/ub)
    t2=1/(1-2*su**2) if mode=="wide" else Q(1)
    total=defaultdict(Q)
    for i,j in product(range(1,n),repeat=2):
        k=(-i-j)%n
        if k==0:
            continue
        triple=tuple(sorted(min(l,n-l) for l in (i,j,k)))
        multiplicity=2**sum(2*l!=n for l in triple)
        h=max(abs(sum(cot[l][d] for l in (i,j,k))) for d in (0,1))
        squared=(4*su**2/6)**2*(1+t2*h**2/9) if mode!="moment" else Q(1)
        total[triple]+=root_upper(squared/multiplicity)
    return m,total,su


def check_six():
    from itertools import permutations
    tests=[
        ("wide",Q(".60"),Q("1.48"),Q(".16"),Q(1)),
        ("unit",Q(".50"),Q("1.27"),Q(".14"),Q(".84")),
        ("moment",Q("2.13"),Q(6),Q(".71"),Q("3.4"))]
    # Q(6) in the moment line is exact. The triple (1,2,3) has twelve
    # ordered signed copies with normalization 1/2, giving exactly six.
    ids=[(1,1,2),(1,2,3),(2,2,2)]
    for mode,a,b,c,limit in tests:
        _,coeffs,_=coefficients(6,mode)
        require(set(coeffs)==set(ids),"n=6 triples")
        for key,upper in zip(ids,(a,b,c)):
            if mode=="moment" and key==ids[1]:
                require(coeffs[key]==6+Q(12,10**9),"n=6 multiplicity")
            else:
                require(coeffs[key]<=upper,"n=6 coefficient")
        for x,y,z in permutations((1+X+Y,1+Y,Polynomial(1))):
            S=x*x+y*y+z*z
            Z=x*x+Q(1,3)*y*y+Q(1,4)*z*z
            D=Q(2,3)*y*y+Q(3,4)*z*z
            P=limit**2*S*D*(S if mode=="moment" else Z)-(a*x*x*y+b*x*y*z+c*y**3)**2
            P=P*(1+X+Y)**2
            require(min(P.values())>=0 and max(sum(i) for i in P)<=8,"n=6 cone")
    require(Q(".84")+root_upper(Q(1,8))*Q(".4")<1,"n=6 margin")
    print("Dimension six: all 18 cones passed")


def matrix_bound(n,mode):
    from collections import defaultdict
    m,coeffs,sine=coefficients(n,mode)
    columns=defaultdict(dict)
    for triple,b in coeffs.items():
        weights={}
        for i in set(triple)-{1}:
            pair=list(triple)
            pair.remove(i)
            j,k=pair
            def w(e):
                if mode=="moment":
                    return Q(2,1+int(j==k))
                return (m[j][e]+m[k][e])/(1+int(j==k))
            weights[i,j,k]=((1-m[i][1])*w(0),(1-m[i][0])*w(1))
        lower=sum(lb for lb,ub in weights.values())
        require(lower>0,"positive denominator")
        for (i,j,k),(lb,ub) in weights.items():
            require(i not in columns[j,k],"unique triple")
            columns[j,k][i]=b*root_upper(ub)/lower
    row=defaultdict(Q)
    for col in columns.values():
        for i,u in col.items():
            row[i]+=u*sum(col.values())
    return root_upper(max(row.values())),sine


def check_middle():
    for n in range(7,14):
        wide,s=matrix_bound(n,"wide")
        unit,_=matrix_bound(n,"unit")
        moment,_=matrix_bound(n,"moment")
        if n==7:
            limits=Q(".90"),Q(".76"),Q("3.67")
        elif n==8:
            limits=Q(".90"),Q(".72"),Q("4.00")
        else:
            limits=Q(".90"),Q(".61"),Q("4.40")
        require(wide<limits[0] and unit<limits[1] and moment<limits[2],
                f"matrix bound n={n}")
        require(limits[1]+root_upper(s*s/2)*(limits[2]-3)<1,f"margin n={n}")
        def rounded(u):
            v=-((-10000*u)//1)
            return f"{v//10000}.{v%10000:04}"
        print(f"  n={n}: matrix upper bounds",*(rounded(u) for u in (wide,unit,moment)))
    print("Dimensions 7 to 13: all matrix bounds passed")


def check_symmetric():
    # C3(R) decreases on R>1. Evaluate rigorous upper bounds at R5 and R6.
    for R, c3, c4 in [(Q("2.618"), Q("2.46"), Q("2.77")),
                      (Q(3), Q("2.37"), Q("3.30"))]:
        bound = root_upper(2 - 2/R) + (1 + root_upper(Q(1, 2))) * root_upper(1 / (R - 1))
        require(bound < c3 and c3**2 + c4 < 9, "symmetric moment bounds")
    require(Q("2.236")**2 < 5 and Q(22, 7)**2 / 3 < Q("3.30"), "R5 and C4 bounds")
    # Polynomial coefficients of (u-delta)^2 times the two scalar majorants.
    # Each list contains the coefficients in powers of u, with E u = 0.
    p, d = X, Y
    B = 1 + d
    for case in (1, 2):
        if case == 1:
            maj = [(1-p)*B+p, p]
            target = [d**2 + (1-p)*d**3, None, -3*p*d, p]
            offset = B
        else:
            maj = [(2-p)*B+p-1, (2-p)*B+2*(p-1), p-1]
            target = [d**2+(2-p)*d**3, None, -3*p*d-3*(2-p)*d**2,
                      p+(4-3*p)*d, p-1]
            offset = B**2
        coeffs = [Polynomial() for _ in target]
        for i, x in enumerate([d**2, -2*d, Polynomial(1)]):
            for j, y in enumerate(maj):
                coeffs[i+j] += x*y
        coeffs[2] -= offset
        for j, expected in enumerate(target):
            if expected is not None:
                identical(coeffs[j], expected, f"moment coefficient {case}.{j}")
    identical(B * (2*d*B*d - d**2 - (1-p)*d**3),
              d**2 * B**2 + p*d**3*B, "symmetric shift below one")
    p, V = X, Y
    d = Q(3, 2)*p*V
    T = 1 + Q(3, 2)*(4-3*p)*V
    identical((1+d)**2 - T**2, 12*(p-1)*V + d**2 - (T-1)**2,
              "symmetric shift above one")
    print("Symmetric appendix moment bounds and polynomial expansions: OK")


def check_critical():
    # Bernoulli's comparison for b=1 and 4-1/8000 <= a < 4.
    require((10**3 + 9**3 + 2*7**3)**2 == 5_832_225, "witness denominator")
    require(1 + 8000*Q(327, 5_832_225) > Q(10, 7), "Bernoulli comparison")
    # Quartic expansions of H and D, written using the projection formula.
    p, d = X, Y
    identical((p*Q(1,2))**2 + p*(p-2)*Q(1,3), p*(7*p-8)*Q(1,12),
              "unprojected coefficient in H")
    for k, target in ((3,-d*Q(1,3)), (4,d*(d+2)*Q(1,12))):
        identical(-2*fall(1-d,k), (6 if k==3 else 24)*(1-d**2)*target,
                  f"edge expansion, order {k}")
    # Mean identities in n=4, without normalizing (A^2+B^2)/2.
    a, b = X, Y
    u, v, m = (a*a-b*b)*Q(1,2), a*b, (a*a+b*b)*Q(1,2)
    signs = [1,-1,1,-1]
    f = [a,b,-a,-b]
    g = [f[(i+1)%4]-f[i] for i in range(4)]
    def avg(terms):
        return Q(1,4)*sum(terms)
    identical(m*m, u*u+v*v, "circle identity")
    identical(avg(f[i]**2*signs[i] for i in range(4)), u, "v^2 w")
    identical(avg(-2*g[i]**2*signs[i] for i in range(4)), 4*v, "Dv^2 Dw")
    identical(avg((2*f[i]+g[i])*g[i]**3 for i in range(4)), 4*u*v, "mixed quartic")
    identical(avg(t**4 for t in f), m*m + u*u, "v^4")
    identical(avg(t**4 for t in g), 4*(m*m + v*v), "Dv^4")
    # Minimize the quartic and replace d^2 with p(2-p).
    d2 = p*(2-p)
    H4 = p*(7*p-8)*Q(1,12)
    base = Q(9,4)*p*p-H4+d2*Q(1,6)
    xx = base - H4-Q(9,4)*p*p
    xy_over_d = Q(1,3)-3*p
    yy = base + d2*Q(1,6)-d2
    identical(xx, p*(5-4*p)*Q(1,3), "n=4 X^2 term")
    identical(xy_over_d, (1-9*p)*Q(1,3), "n=4 XY term")
    identical(yy, p*(7*p-2)*Q(1,3), "n=4 Y^2 term")
    identical(xx*yy-d2*xy_over_d**2*Q(1,4),
              -p*(31*p**3+8*p*p+3*p+2)*Q(1,36),"n=4 determinant")
    # Complete squares for n>=5. Multiply through by 8(3-lambda).
    lam = Y
    ld2 = lam - 2*(p-1)**2
    numerator = (3-lam)*(11*p*p+8*p+ld2) - 9*p*p - ld2*(4-lam)
    identical(numerator,(26-11*lam)*p*p+(20-8*lam)*p+2-lam,
              "n>=5 minimum quartic")
    print("Critical curves and four-variable interval: OK")


if __name__ == "__main__":
    check_low_dimensions()
    check_scalar()
    check_large()
    check_six()
    check_middle()
    check_symmetric()
    check_critical()
    print("All exact arithmetic checks passed.")
