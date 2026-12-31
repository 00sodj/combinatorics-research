"""Exact checks for order-two.md. Run with Python 3.10+; standard library only.

The combinatorial check uses ranks of future neighbours, without the suffix
classification. The numerical check uses rational intervals rounded outwards.
No files are read or written.
"""

from fractions import Fraction as F
from math import prod


def path_moments(word):
    """Return P(the word occurs) and E[1{the word occurs} times missing count]."""
    path = [0]
    for axis in word:
        path.append(path[-1] ^ (1 << axis))
    if len(set(path)) != len(path):
        return F(0), F(0)

    # The chosen neighbour must precede every later neighbouring centre at
    # each step. Requiring an additional vertex to survive adds one candidate
    # at each centre adjacent to it. All the local permutations are fresh.
    constraints = [
        1 + sum((x ^ y).bit_count() == 1 for y in path[i + 2 :])
        for i, x in enumerate(path[:-1])
    ]
    survive = F(1, prod(constraints))
    missing = F(0)
    for axis in set(word):
        y = path[-1] ^ (1 << axis)
        if y in path:
            missing += survive
        else:
            keep_y = F(1, prod(k + ((x ^ y).bit_count() == 1)
                               for x, k in zip(path, constraints)))
            missing += survive - keep_y
    # A direction outside the word cannot produce a deleted neighbour.
    return survive, missing


def kappa(j):
    return (F(0), F(1), F(3, 2))[min(2, j)]


def delta(j):
    return (F(0), F(0), F(0), F(1, 4), F(17, 12))[min(4, j)]


def check_paths(max_depth=20):
    count = 0
    for j in range(max_depth + 1):
        assert path_moments(range(j)) == (F(1), kappa(j))
        nonzero = {}
        for i in range(j):
            for k in range(i + 1, j):
                word = list(range(j))
                word[k] = i
                p, m = path_moments(word)
                excess = m - p * kappa(j)
                if excess:
                    nonzero[(j - i, j - k)] = excess
                count += 1
        expected = {}
        if j == 3:
            expected = {(3, 1): F(1, 4)}
        if j >= 4:
            expected = {(3, 1): F(1, 2), (4, 2): F(1, 6), (4, 1): F(3, 4)}
        assert nonzero == expected, (j, nonzero)
        assert sum(nonzero.values()) == delta(j)
    print(f"Depths 0..{max_depth}: all distinct words and {count} single-repeat patterns passed")


def floor(x):
    return x.numerator // x.denominator


class I:
    """Rational interval arithmetic with outward rounding to a fixed grid."""
    grid = 10**65

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        assert lo <= hi
        self.lo = F(floor(F(lo) * self.grid), self.grid)
        self.hi = F(-floor(-F(hi) * self.grid), self.grid)

    @staticmethod
    def cast(x):
        return x if isinstance(x, I) else I(x)

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, other):
        other = I.cast(other)
        return I(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        other = I.cast(other)
        products = [x * y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return I(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = I.cast(other)
        assert other.lo > 0 or other.hi < 0
        return self * I(1 / other.hi, 1 / other.lo)

    def show(self, name, digits=24):
        scale = 10**digits

        def present(i):
            integer, remainder = divmod(abs(i), scale)
            return ("-" if i < 0 else "") + f"{integer}.{remainder:0{digits}d}"

        lo = present(floor(self.lo * scale))
        hi = present(-floor(-self.hi * scale))
        print(f"{name:12s} [{lo}, {hi}]")


def log_five():
    z, n = F(2, 3), 200
    lower = 2 * sum(z ** (2 * i + 1) / (2 * i + 1) for i in range(n))
    error = 2 * z ** (2 * n + 1) / ((2 * n + 1) * (1 - z * z))
    return I(lower, lower + error)


def exp_minus(x):
    assert 0 < x < 1
    term = total = F(1)
    for k in range(1, 62):
        term *= -x / k
        total += term
    return I(total, total - term)


def check_coefficients():
    b = log_five()
    low = F("2.8405322417235604711638855518542146279869")
    high = low + F(1, 10**40)
    assert (low * exp_minus(low / 5) - b).hi < 0
    assert (high * exp_minus(high / 5) - b).lo > 0
    c = I(low, high)
    a = c / 5
    q = a * b
    assert q.hi < 1 and a.hi < 1 < b.lo
    H = b * (b - a*a + 3*a*(b-1)) / (2*(1-q)) + q/2 + c - a
    g = H * (1-q) / (b-q)
    h = c * g

    def t(j):
        return a if j % 2 else b

    def solve(rhs, start):
        # Solve x_j = rhs(j) - t_j x_{j+1}. The tail begins at an even index.
        assert start % 2 == 0
        x = [None] * (start + 2)
        x[start] = (rhs(start) - b * rhs(start + 1)) / (1-q)
        x[start+1] = rhs(start+1) - a * x[start]
        for j in range(start - 1, -1, -1):
            x[j] = rhs(j) - t(j) * x[j+1]
        return lambda j: x[j if j < start else start + j % 2]

    L = solve(lambda j: t(j) * (kappa(j) - g + t(j)/2), 2)
    first = L(0) + c - a
    assert first.lo <= 0 <= first.hi

    def rhs(j):
        x = t(j)
        v = (q*q/12 if j >= 1 else 0) + (x*x/4 if j >= 2 else 0)
        return ((L(j)*L(j) + v)/2 + x*delta(j)
                + x*kappa(j)*(L(j+1) + g - x/2)
                + x*(x-g)*L(j+1) + x*x*g - x*x*x/3)

    C = solve(rhs, 4)
    Z = C(0) + (c-a)*(g+L(0))
    rate = a*(1-q)*Z*Z/4
    shift = Z*c*(1-q)/(b-q)
    for label, value in [("c", c), ("q", q), ("h_star", h), ("g", g),
                         ("L_0", L(0)), ("C_0", C(0)), ("Z", Z),
                         ("rate", rate), ("k_star", shift)]:
        value.show(label)
    assert Z.lo > 0 and rate.lo > 0 and shift.lo > 0


if __name__ == "__main__":
    check_paths()
    check_coefficients()
