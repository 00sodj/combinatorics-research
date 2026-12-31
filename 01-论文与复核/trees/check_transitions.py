"""Exact checks for transitions.tex. Python 3.9+, standard library only.

The symbolic calculation keeps every term through total degree two
in s and t, with no truncation in theta. No numerical differentiation,
floating-point comparisons or sampled asymptotics are used.
"""

from fractions import Fraction as R
from functools import lru_cache


def require(test, *details):
    if not test:
        raise ArithmeticError(details)


class Series:
    """Q[s,t,theta,c]/((s,t)^3, c^2-1/3). Keys list the four exponents."""

    def __init__(self, value=0):
        if isinstance(value, Series):
            self.terms = value.terms
        elif isinstance(value, dict):
            self.terms = {key: a for key, a in value.items() if a != 0}
        else:
            self.terms = {(0, 0, 0, 0): R(value)} if value else {}

    def __neg__(self):
        return Series({key: -a for key, a in self.terms.items()})

    def __add__(self, other):
        terms = self.terms.copy()
        for key, a in Series(other).terms.items():
            terms[key] = terms.get(key, 0)+a
        return Series(terms)

    __radd__ = __add__

    def __sub__(self, other):
        return self+(-Series(other))

    def __rsub__(self, other):
        return Series(other)-self

    def __mul__(self, other):
        out = {}
        for (i, j, k, r), a in self.terms.items():
            for (u, v, w, p), b in Series(other).terms.items():
                if i+j+u+v > 2:
                    continue
                key = i+u, j+v, k+w, (r+p) % 2
                out[key] = out.get(key, 0)+a*b/(3 if r+p == 2 else 1)
        return Series(out)

    __rmul__ = __mul__

    def __truediv__(self, scalar):
        return self*R(1, scalar)

    def __pow__(self, n):
        if not n:
            return Series(1)
        return self*self**(n-1)


s, t, theta, c = [Series({tuple(int(i == j) for i in range(4)): R(1)})
                  for j in range(4)]
one = Series(1)
J = 1+s*t
length = [1-theta*t, 1+(1-theta)*t]
weights = [1-theta, theta]


@lru_cache(None)
def power_sum(j):
    """Coefficients in x of T_j(x) = t sum_{i=1}^{x/t} (it)^j."""
    a = [Series()]*(j+2)
    a[j+1] = one/(j+1)
    if j >= 1:
        a[j] = t/2
    if j >= 2:
        a[j-1] = j*t*t/12
    return a


@lru_cache(None)
def moment(j, arm):
    return sum(a*length[arm]**i for i, a in enumerate(power_sum(j)))


def inner(left, right):
    """Both arms have the same root value in their constant terms."""
    result = s*t*left[0][0]*right[0][0]
    for arm, (p, q) in enumerate(zip(left, right)):
        result += weights[arm]*sum(x*y*moment(i+j, arm)
                                   for i, x in enumerate(p) for j, y in enumerate(q))
    return result


unit = [[one], [one]]
depth = [[Series(), one], [Series(), one]]


def product(f):
    """Arm polynomials for Kf, using the min-kernel correction."""
    A, B = inner(unit, f), inner(depth, f)
    arm_values = []
    for arm, q in enumerate(f):
        result = [B, A]+[Series()]*len(q)
        for j, coeff in enumerate(q):
            scale = 2*s*coeff
            result[1] -= scale*moment(j, arm)
            for i, value in enumerate(power_sum(j)):
                result[i+1] += scale*value
            for i, value in enumerate(power_sum(j+1)):
                result[i] -= scale*value
        while not result[-1].terms:
            result.pop()
        arm_values.append(result)
    require(not (arm_values[0][0]-arm_values[1][0]).terms)
    return arm_values


def filtered(f):
    """K(K - (1/2-c)I)f."""
    y = product(f)
    result = product(y)
    for arm in range(2):
        for i, x in enumerate(y[arm]):
            result[arm][i] += (c-R(1, 2))*x
    return result


def expansion():
    v = [[c, one], [c, one]]
    w = filtered(filtered(v))
    den = inner(unit, product(unit))*inner(w, w)
    num = J*inner(w, product(w))
    require((0, 0, 0, 0) in den.terms)
    P = R(1, 10)+37*c/60
    Q = -R(73, 1050)+19*c/225
    expected = (R(1, 2)+c-c*t/4-(R(1, 10)-c/15)*s
                +c*(R(7, 32)+theta*(1-theta)/2)*t*t+P*s*t+Q*s*s)
    diff = num-den*expected
    require(not diff.terms, diff.terms)
    print("The filtered quotient agrees through degree two in s,t.")
    print("P = 1/10 + (37/60)c, Q = -73/1050 + (19/225)c")


def intervals(n, m):
    """Collatz inequalities from the full labelled spider at D^24 1."""
    def image(x):
        mass = sum(x)
        y = [0]*n
        y[0] = sum((1+(i-1)//m)*x[i] for i in range(1, n))
        for j in range(1, m+1):
            z, tail = y[0], sum(x[j::m])
            for i in range(j, n, m):
                z += mass-2*tail
                y[i] = z
                tail -= x[i]
        return y

    y = image([1]*n)
    total = sum(y)
    for _ in range(24):
        x, y = y, image(y)
    ratios = [1-R(total*a, n*b) for a, b in zip(x, y)]
    return min(ratios), max(ratios)


def finite_examples():
    data = {}
    for n in (879, 880, 899, 900):
        # H > 11 by the preceding shape theorem.
        bounds = {m: intervals(n, m) for m in range(2, (n-2)//11+1)}
        best = max(bounds, key=lambda m: bounds[m][0])
        lo, hi = bounds[best]
        require(all(high < lo for m, (_, high) in bounds.items() if m != best))
        left, right = lo*10**14, hi*10**14
        print("n=%d, arms=%d, 10^14 E in [%d, %d]" %
              (n, best, int(left), int(right)+1))
        data[n] = best, lo, hi
    require(data[879][0] > data[880][0])
    require(data[899][1] > data[900][2])


if __name__ == "__main__":
    expansion()
    finite_examples()
    print("All exact checks passed.")
