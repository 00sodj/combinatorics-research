"""Independent integer audit of the algebra for bridge-sine and join-theorem.

Use ordinary exponent triples. X, S and r are cleared separately;
the polynomial for the upper estimate keeps the first three Taylor terms.
"""
from collections import defaultdict

if not __debug__:
    raise SystemExit("Enable assertions.")


class Poly(dict):
    def __add__(self, other):
        result = defaultdict(int, self)
        for key, value in as_poly(other).items():
            result[key] += value
        return Poly((k, v) for k, v in result.items() if v)

    __radd__ = __add__

    def __neg__(self):
        return Poly((k, -v) for k, v in self.items())

    def __sub__(self, other):
        return self + -other

    def __rsub__(self, other):
        return other + -self

    def __mul__(self, other):
        result = defaultdict(int)
        other = as_poly(other)
        for (i, j, k), a in self.items():
            for (l, m, n), b in other.items():
                result[i+l, j+m, k+n] += a*b
        return Poly((k, v) for k, v in result.items() if v)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        value = as_poly(1)
        for _ in range(exponent):
            value *= self
        return value


def as_poly(x):
    if isinstance(x, Poly):
        return x
    return Poly({(0, 0, 0): x}) if x else Poly()


def positive(p, strict=True):
    assert p and min(p.values()) > 0
    if strict:
        assert p.get((0, 0, 0), 0) > 0
    return len(p)


def f(n, upper):
    # n-1/4 + 1/(k n)
    k = 28 if upper else 32
    return k*n*(4*n-1)+4, 4*k*n


def g(n, upper):
    # n+1/4 + 1/(8*(4n+j))
    d = 4*n+(1 if upper else 2)
    return 2*d*(4*n+1)+1, 8*d


def recurrence(n):
    for upper in [False, True]:
        a, b = f(n, upper)
        c, d = f(n+1, upper)
        u = 4*n*n*b*c - (2*n+1)**2*a*d
        a, b = g(n, upper)
        c, d = g(n+1, upper)
        v = (2*n+1)**2*b*c - 4*(n+1)**2*a*d
        print("Gamma comparison", "upper" if upper else "lower",
              positive(-u if upper else u, False),
              positive(-v if upper else v, False))
    positive(25*(4*n-1)*(100*n+48) - (100*n-39)*(100*n+61))


def differences(a, b, d, lower):
    # S = (increment of the marked probability times pi/2)^2 / X.
    m = a+b+d-1
    c, v = (39, 100) if lower else (13, 25)
    H, J = v*(b+d)-c, v*(a+d)-c
    aa, ab = f(a, lower)
    ba, bb = f(b, lower)
    Xn, Xd = v*v*aa*ba, H*J*ab*bb
    ma, mb = g(m, not lower)
    da, db = g(d, lower)
    Sn = H*J*ma*db
    Sd = v*v*(b+d)**2*(2*a-1)**2*mb*da
    if lower:
        t, w = 16*H*H+12*H*v-v*v, 8*v*H
    else:
        t, w = 4*H+3*v, 2*v
    rn, rd = 2*(a-1)*(t-w), (2*a-1)*t
    assert positive(t-w) and positive(rd-rn)
    # 1-X, 1-XS, 1-XS/2-rX.
    aux = (positive(Xd-Xn), positive(Xd*Sd-Xn*Sn),
           positive(2*Sd*(Xd*rd-Xn*rn)-Xn*Sn*rd))
    # 1-rX-(1-r)^2/S -(4-rX)XS/12.
    L = 12*Xd*rd*(Xd*rd-Xn*rn)*Sn*Sd
    L -= 12*Xd**2*(rd-rn)**2*Sd**2
    L -= (4*Xd*rd-Xn*rn)*Xn*Sn**2*rd
    if not lower:
        # Reverse sign and include (16-rX)(XS)^2/360.
        L = -30*Xd*Sd*L - (16*Xd*rd-Xn*rn)*Xn**2*Sn**3*rd
    print("Increment", "lower" if lower else "upper", *aux, positive(L),
          "total degree", max(map(sum, L)))


def analytic(t):
    p = 40*(1+t)**2*(3+t)**2 + 8*(1-t)**2*(2+t)**2*(5+3*t)
    p -= 9*(3+t)**3*(2+t)
    assert positive(p) == 6
    coeffs = tuple(p[i, 0, 0] for i in range(6))
    assert coeffs == (34, 167, 259, 229, 119, 24)
    print("Continuous comparison", *coeffs)


if __name__ == "__main__":
    x, y, z = [Poly({k: 1}) for k in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    recurrence(1+x)
    differences(1+x, 1+y, 1+z, True)
    differences(1+x, 1+y, 1+z, False)
    analytic(x)
    print("PASS")
