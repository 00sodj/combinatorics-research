"""Exact certificates for uniqueness.tex. Run python check_uniqueness.py.

Python 3.9+, standard library only. All decisions are made with integer
and rational arithmetic. No floating-point approximations are used.
"""

from fractions import Fraction as R
from math import comb


def require(test, *details):
    if not test:
        raise ArithmeticError(details)


class Number:
    """a + b*c with c positive and c^2 = 1/3."""

    def __init__(self, a, b=0):
        if isinstance(a, Number):
            self.a, self.b = a.a, a.b
        else:
            self.a, self.b = R(a), R(b)

    def __add__(self, x):
        x = Number(x)
        return Number(self.a+x.a, self.b+x.b)

    __radd__ = __add__

    def __mul__(self, x):
        x = Number(x)
        return Number(self.a*x.a+self.b*x.b/3, self.a*x.b+self.b*x.a)

    __rmul__ = __mul__

    def __neg__(self):
        return Number(-self.a, -self.b)

    def __sub__(self, x):
        return self+(-Number(x))

    def __rsub__(self, x):
        return Number(x)-self

    def __truediv__(self, x):
        return self*R(1, x)

    def __eq__(self, x):
        x = Number(x)
        return self.a == x.a and self.b == x.b

    def __repr__(self):
        return f"({self.a}) + ({self.b}) c"

    def sign(self):
        if self.a < 0:
            return -(-self).sign()
        if self.a == 0:
            return int(self.b > 0)-int(self.b < 0)
        if self.b >= 0:
            return 1
        return 1 if 3*self.a*self.a > self.b*self.b else -1


ZERO = Number(0)


class Polynomial:
    """Sparse polynomial in s,t,theta over the field of Number."""

    def __init__(self, x):
        if isinstance(x, Polynomial):
            self.terms = x.terms
        elif isinstance(x, dict):
            self.terms = {k: v for k, v in x.items() if v != 0}
        elif x == 0:
            self.terms = {}
        else:
            self.terms = {(0, 0, 0): Number(x)}

    def __neg__(self):
        return Polynomial({k: -v for k, v in self.terms.items()})

    def __add__(self, x):
        terms = self.terms.copy()
        for k, v in Polynomial(x).terms.items():
            terms[k] = terms.get(k, ZERO)+v
        return Polynomial(terms)

    __radd__ = __add__

    def __sub__(self, x):
        return self+(-Polynomial(x))

    def __rsub__(self, x):
        return Polynomial(x)-self

    def __mul__(self, x):
        terms = {}
        for (i, j, k), b in Polynomial(x).terms.items():
            for (r, s, t), e in self.terms.items():
                q = i+r, j+s, k+t
                terms[q] = terms.get(q, ZERO)+b*e
        return Polynomial(terms)

    __rmul__ = __mul__

    def __truediv__(self, x):
        return self*R(1, x)

    def __pow__(self, n):
        if n == 0:
            return Polynomial(1)
        return self*self**(n-1)

    def degrees(self):
        return tuple(max(k[i] for k in self.terms) for i in range(3))


def differences():
    """Build both cleared Rayleigh inequalities, using the depth grids."""
    s, t, theta = [Polynomial({q: Number(1)}) for q in
                   ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    c = Polynomial(Number(0, 1))
    z = c*(1+3*t/4)+s/2
    J = 1+s*t

    def moments(ell):
        # T_j = t sum_{r=1}^L (rt)^j. Use the telescoping difference
        # (rt)^(j+1) - ((r-1)t)^(j+1) and ell = L*t.
        result = []
        for j in range(7):
            lower = sum((-1)**(j-i)*comb(j+1, i)*t**(j-i)*result[i]
                        for i in range(j))
            result.append((ell**(j+1)-lower)/(j+1))
        return result

    levels = [1-theta*t, 1+(1-theta)*t]
    arms = [moments(ell) for ell in levels]
    M = [(1-theta)*x+theta*y for x, y in zip(*arms)]
    m1, m2 = M[1:3]
    A = m1+J*z
    B = m2+z*m1
    C = m2+2*z*m1+J*z*z
    U = 2*(J*m1-s*m2)
    X, Y = s*t*z*B, s*t*B*B
    for ell, r, weight in zip(levels, arms, [1-theta, theta]):
        L = A-s*(ell*ell+ell*t+2*z*ell+t*t/3+z*t)
        g = [B, L, s*z, s/3]
        X += weight*sum(gi*(z*r[i]+r[i+1]) for i, gi in enumerate(g))
        Y += weight*sum(gi*gj*r[i+j] for i, gi in enumerate(g)
                        for j, gj in enumerate(g))
    F0 = c+R(1, 2)-c*t/4-(R(1, 10)-c/15)*s
    lower = F0+t*t/10+2*t*s/5-3*s*s/100
    upper = F0+t*t/5+t*s/2-s*s/100
    return J*X-U*C*lower, U*X*upper-J*Y


def transform(poly, k, lo, hi):
    """Use (lo+hi*u)/(1+u) in variable k and clear (1+u)^degree."""
    d = poly.degrees()[k]
    matrix = {}
    for i in range(d+1):
        for j in range(d+1):
            matrix[i, j] = sum(comb(i, a)*lo**(i-a)*hi**a*comb(d-i, j-a)
                               for a in range(max(0, j+i-d), min(i, j)+1))
    out = {}
    for key, coefficient in poly.terms.items():
        i = key[k]
        for j in range(d+1):
            if matrix[i, j] == 0:
                continue
            index = key[:k]+(j,)+key[k+1:]
            out[index] = out.get(index, ZERO)+coefficient*matrix[i, j]
    return Polynomial(out)


def coefficients():
    for high, poly in enumerate(differences()):
        name = "upper" if high else "lower"
        degrees = (6, 10, 8) if high else (6, 8, 6)
        require(poly.degrees() == degrees, name, poly.degrees())
        print(f"{name} multidegree {degrees}")
        poly = transform(poly, 0, R(0), R(1, 2 if high else 10))
        poly = transform(poly, 1, R(0), R(1, 11 if high else 20))
        for half in range(2):
            result = transform(poly, 2, R(half, 2), R(half+1, 2))
            for index, value in result.terms.items():
                require(value.sign() > 0, name, half, index, value)
            count = len(result.terms)
            require(count == (666 if high else 420), count)
            print(f"  theta in [{half}/2,{half+1}/2], {count} positive coefficients")


def endpoints():
    """Simple rational comparisons at the boundaries of the arm window."""
    c = Number(0, 1)
    a, b = c/4, R(1, 10)-c/15
    low, high = R(47, 100), R(92, 100)
    witness = R(189, 1000)
    for x in (R(65, 100), R(69, 100)):
        require((witness-(a*x+b/x)).sign() > 0)
    x = R(65, 100)
    require(x*x/10+R(2, 5)-R(3, 100)/(x*x) > R(37, 100))
    for x, margin in ((low, R(16, 100)), (high, R(3, 100))):
        gap = a*x+b/x-witness
        cost = x*x/5+R(1, 2)-R(1, 100)/(x*x)-R(37, 100)
        require(gap.sign() > 0 and (30*gap-cost-margin).sign() > 0)
    require((a-b/(low*low)).sign() < 0)
    require((a-b/(high*high)-R(2, 55)-R(1, 1500)/(high**3)).sign() > 0)
    require(R(2, 3)/(high*high)+1/(30*high)+R(2, 900) < R(84, 100))
    require(2*(30/high+R(16, 100)) > 30/low+R(101, 100))
    require(R(2, 3)/(30*low)+R(3, 900) < R(1, 10))
    require(4*high*high < 4*R(9, 10))
    print("All arm-window and mean-ratio comparisons passed.")


def bounds(n, m, steps):
    """Integer distance products with the two arm orbits kept separately."""
    h, r = divmod(n-1, m)
    weights = [m-r, r]

    def product(x):
        # Each list starts with a copy of the centre. A zero-weight
        # orbit, when r=0, is ignored in all totals and inner products.
        y = []
        centre = sum(w*sum(j*t for j, t in enumerate(z) if j)
                     for w, z in zip(weights, x))
        total = x[0][0]+sum(w*sum(z[1:]) for w, z in zip(weights, x))
        for z in x:
            mass, value = sum(z[1:]), centre
            row = [value]
            for entry in z[1:]:
                value += total-2*mass
                mass -= entry
                row.append(value)
            y.append(row)
        return y

    def dot(x, y):
        return x[0][0]*y[0][0]+sum(w*sum(a*b for a, b in zip(z[1:], t[1:]))
                                  for w, z, t in zip(weights, x, y))

    ones = [[1]*(h+1+i) for i in (0, 1)]
    U = dot(ones, product(ones))
    x = [[7*m*j+4*(n-1) for j in range(h+1+i)] for i in (0, 1)]
    for _ in range(steps):
        x = product(x)
    y = product(x)
    p = dot(x, y)
    return R(n*p, U*dot(x, x)), R(n*dot(y, y), U*p)


def finite():
    verified = refined = 0
    for n in range(300, 901):
        candidates = {m: bounds(n, m, 1) for m in range(2, (n-2)//11+1)}
        verified += len(candidates)
        target = max(a for a, _ in candidates.values())
        finalists = {m: bounds(n, m, 15) for m, (_, b) in candidates.items() if b >= target}
        refined += len(finalists)
        win = max(finalists, key=lambda m: finalists[m][0])
        best = finalists[win][0]
        require(best >= target, n, "lower bound weakened")
        require(all(upper < best for m, (_, upper) in finalists.items() if m != win),
                n, "overlap")
    print(f"Orders 300 through 900: {verified} spiders, {refined} refined.")


if __name__ == "__main__":
    coefficients()
    endpoints()
    finite()
    print("All exact checks passed.")
