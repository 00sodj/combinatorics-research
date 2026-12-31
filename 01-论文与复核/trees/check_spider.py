"""Exact algebra checks for spider-asymptotics.tex.

Run python check_spider.py with Python 3.9+ and the standard library.
The finite algebra and example checks use only rational arithmetic.
No sampling is used to infer a limiting estimate or an optimal shape.
"""

from fractions import Fraction as R
from math import comb


def check(actual, expected):
    if actual != expected:
        raise ArithmeticError(actual, expected)


class Number:
    """The quadratic field Q(c), c = 1/sqrt(3), represented by a+b*c."""

    def __init__(self, a, b=0):
        if isinstance(a, Number):
            self.a, self.b = a.a, a.b
        else:
            self.a, self.b = R(a), R(b)

    def __add__(self, x):
        x = Number(x)
        return Number(self.a + x.a, self.b + x.b)

    __radd__ = __add__

    def __mul__(self, x):
        x = Number(x)
        return Number(self.a*x.a + self.b*x.b/3, self.a*x.b + self.b*x.a)

    __rmul__ = __mul__

    def __neg__(self):
        return Number(-self.a, -self.b)

    def __sub__(self, x):
        return self + (-Number(x))

    def __rsub__(self, x):
        return Number(x) - self

    def __truediv__(self, x):
        x = Number(x)
        norm = x.a*x.a - x.b*x.b/3
        return self * Number(x.a/norm, -x.b/norm)

    def __rtruediv__(self, x):
        return Number(x) / self

    def __eq__(self, x):
        x = Number(x)
        return (self.a, self.b) == (x.a, x.b)

    def __repr__(self):
        return f"({self.a}) + ({self.b}) c"


def integral_product(p, q):
    """Integral of p(x)q(x) on [0,1], coefficients in increasing order."""
    return sum(Number(x)*y/(i+j+1) for i, x in enumerate(p)
               for j, y in enumerate(q))


def endpoint_check():
    """Verify the grid correction exactly by polynomial interpolation.

    Put L=H+xi. Multiply the two-dimensional grid sum by H^5.
    Its numerator is the sum, over k=0,...,L-1, of the squares of
    sum_{i=k+1}^L(i+zH), by counting min(i,j) once per k. It is
    polynomial in H,xi,z with total degree <=5 in H,xi, degree <=2
    in z. A polynomial on an integer grid is recovered by forward
    differences. Its leading two H coefficients are compared below.
    """
    for z in range(3):
        tail = [R(1, 2)+z, -z, -R(1, 2)]
        I = integral_product(tail, tail)
        check(I, R(2, 15) + 5*R(z, 12) + R(z*z, 3))
        for xi in range(6):
            edge = (1 + 2*xi)*(1+z)*(R(1, 3) + R(z, 2))
            values = []
            for H in range(6):
                L = H + xi
                grid = sum(sum(i+z*H for i in range(k+1, L+1))**2
                           for k in range(L))
                values.append(grid-I*H**5-edge*H**4)
            # The residual must have degree at most 3 in H.
            for _ in range(4):
                values = [b-a for a, b in zip(values, values[1:])]
            check(values, [0, 0])


def product(x, y):
    """Product of two series through degree two."""
    return [sum(Number(x[i])*y[k-i] for i in range(k+1)) for k in range(3)]


def quotient(x, y):
    q = []
    for k in range(3):
        q.append((Number(x[k])-sum(q[i]*y[k-i] for i in range(k)))/y[0])
    return q


def expansion_check():
    c = Number(0, 1)
    lam = c + R(1, 2)
    norm = c + R(2, 3)
    neg_norm = R(2, 3) - c
    check(2*(lam - lam*lam/norm), c/2)
    check(1-1/lam, 7-12*c)

    # In the unnormalized polynomial g, the factor sqrt(norm) is omitted.
    g = [0, 2*lam, -c, -R(1, 3)]
    B0 = integral_product(g, [c, 1])/norm
    cross = integral_product(g, [-c, 1])
    cross_sq = cross*cross/(norm*neg_norm)
    g_sq = integral_product(g, g)/norm
    check(B0, R(13, 30) + 3*c/5)
    check(cross_sq, R(4, 225))
    check(g_sq, R(23, 70) + 11*c/21)
    B2 = (g_sq-B0*B0)/lam + (1/(2*c)-1/lam)*cross_sq
    check(B2, -R(1, 350) + c/25)

    a, b = c/4, R(1, 10)-c/15
    P, Q = R(1, 10)+37*c/60, -R(73, 1050)+19*c/225
    # Substitute t=T*u, s=S*u. Through u^2 each coefficient has
    # degree at most two in T,S separately, and at most one in w.
    for T in range(3):
        for S in range(3):
            for w in (R(0), R(1, 4)):
                scale = [1, 0, T*S]
                mu = quotient([R(1, 2), R(T, 2), w*T*T/2], scale)
                nu = quotient([R(1, 3), R(T, 2), (w+R(1, 6))*T*T], scale)
                d1 = nu[1]/(2*c)
                d = [c, d1, (nu[2]-d1*d1)/(2*c)]
                check(product(d, d), nu)
                eig = [x+y for x, y in zip(mu, d)]
                mean = [2*x for x in mu]
                rank2 = c*(R(7, 32)+w/2)*T*T
                check(quotient(eig, mean), [lam, -a*T, rank2+c*S*T/2])
                mc = quotient([0, 2*S*nu[0], 2*S*nu[1]], scale)
                check(mc, [0, R(2*S, 3), S*T])
                I0 = R(2, 15) + 5*c/12 + c*c/3
                I1 = d1*(R(5, 12)+2*c/3) + T*(1+c)*(R(1, 3)+c/2)
                den = product(product(d, eig), product(scale, scale))
                corr = quotient([0, S*I0, S*I1], den)
                check(corr, [0, S*B0, T*S*(R(1, 2)+13*c/20)])
                num = [x-y for x, y in zip(eig, corr)]
                num[2] += S*S*B2
                result = quotient(num, [x-y for x, y in zip(mean, mc)])
                check(result, [lam, -a*T-b*S, rank2+P*S*T+Q*S*S])

    beta2 = b/a
    check(beta2, (18*c-4)/15)
    alpha = 1/beta2
    check(alpha, (30+135*c)/46)
    check(92*alpha*alpha-120*alpha-225, 0)
    gamma = 11*c*beta2/32 + P + Q*alpha
    for name, value in (("B0", B0), ("B2", B2), ("P", P), ("Q", Q),
                        ("beta^2", beta2), ("Gamma", gamma),
                        ("1/N coefficient of E", gamma/lam/lam-4*a*b/lam/lam/lam)):
        print(f"{name} = {value}")


def outward(x, up=False):
    q, r = divmod(x.numerator*10**15, x.denominator)
    return "0.%015d" % (q + (up and r != 0))


def double_star_check():
    """Compute all distances directly from edge lists on twelve vertices."""
    for u, v, vector, expected, total in (
            (8, 2, (3, 4, 5, 6), (68, 95, 117, 142), 274),
            (9, 1, (63, 100, 112, 146), (1400, 2225, 2493, 3250), 260)):
        n = 2+u+v
        D = [[0 if i == j else n for j in range(n)] for i in range(n)]
        for i, j in enumerate([0]+[0]*u+[1]*v, 1):
            D[i][j] = D[j][i] = 1
        for k in range(n):
            for row in D:
                for j in range(n):
                    row[j] = min(row[j], row[k]+D[k][j])
        groups = [0, 1]+[2]*u+[3]*v

        def image(x):
            return [sum(a*b for a, b in zip(row, x)) for row in D]

        check(sum(map(sum, D)), total)
        x = [vector[g] for g in groups]
        y = image(x)
        check(y, [expected[g] for g in groups])
        if u == 8:
            lower = R(n*sum(i*j for i, j in zip(x, y)), total*sum(i*i for i in x))
            check(lower, R(13936, 13563))
        else:
            upper = max(R(n*j, total*i) for i, j in zip(x, y))
            check(upper, R(75, 73))

        for _ in range(60):
            x, y = y, image(y)
        errors = [1-R(total*i, n*j) for i, j in zip(x, y)]
        check(max(errors)-min(errors) < R(1, 10**16), True)
        print(f"T({u},{v}) E in [{outward(min(errors))}, {outward(max(errors), True)}]")
    check(lower > upper, True)


def spider_product(n, m, vector):
    """Distance product from the m arithmetic progressions of vertex indices."""
    S = sum(vector)
    y = [0]*n
    y[0] = sum((1+(i-1)//m)*vector[i] for i in range(1, n))
    for r in range(1, m+1):
        mass, value = sum(vector[r::m]), y[0]
        for i in range(r, n, m):
            value += S-2*mass
            y[i] = value
            mass -= vector[i]
    return y


def fixed_eight_check():
    """Rayleigh certificate F(S(n,8)) > 50/47 for every n >= 125.

    For fixed n modulo 8, the depth of the longest arm is affine in the
    quotient j. At each arm and depth d, D^p 1 is polynomial in (j,d)
    of total degree <= 2p. Induct using the two sums in spider_product:
    sum over all depths of (depth times input), and cumulative sums of
    the mass of each tail. Hence the displayed score below has degree
    <= 12. Its forward differences at 0 give the binomial coefficients.
    """
    for first in range(125, 133):
        score = []
        for j in range(14):
            n = first+8*j
            rows = spider_product(n, 8, [1]*n)
            x = spider_product(n, 8, rows)
            y = spider_product(n, 8, x)
            score.append(47*n*sum(a*b for a, b in zip(x, y))
                         -50*sum(rows)*sum(a*a for a in x))
        coefficients = [sum((-1)**(k-i)*comb(k, i)*score[i] for i in range(k+1))
                        for k in range(14)]
        check(coefficients[13], 0)
        check(min(coefficients[:13]) > 0, True)
        print(f"S({first}+8j,8) Rayleigh certificate: smallest positive "
              f"coefficient {min(coefficients[:13])}")
    for n in (124, 125):
        x = [1]*n
        y = spider_product(n, 8, x)
        total = sum(y)
        for _ in range(36):
            x, y = y, spider_product(n, 8, y)
        errors = [1-R(total*i, n*j) for i, j in zip(x, y)]
        check(max(errors)-min(errors) < R(1, 10**16), True)
        check((max(errors) < R(3, 50)) if n == 124 else (min(errors) > R(3, 50)), True)
        print(f"S({n},8) E in [{outward(min(errors))}, {outward(max(errors), True)}]")


if __name__ == "__main__":
    endpoint_check()
    expansion_check()
    double_star_check()
    fixed_eight_check()
    print("All exact checks passed.")
