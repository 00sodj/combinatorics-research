"""Exact certificate for last-decrease.tex. Run python check_last.py.

Python 3.9+, standard library only. The basic polynomial operations and
the two-orbit integer matrix products are included from check_uniqueness.py
so that this certificate runs independently. No numerical libraries, saved
data or floating-point comparisons are used.
"""

from functools import lru_cache
from itertools import groupby
from math import isqrt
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

# Part I. A uniform fourth-order enclosure.
def variables():
    return [Polynomial({q: Number(1)}) for q in
            ((1, 0, 0), (0, 1, 0), (0, 0, 1))]


def constants(c):
    """The same formula is used for exact polynomials and real intervals."""
    a, b = c/4, R(1, 10)-c/15
    P, Q = R(1, 10)+37*c/60, -R(73, 1050)+19*c/225
    B0, B1 = -R(41, 1050)+311*c/4725, -R(1, 6)-493*c/2100
    B20, e = -R(1, 5)-23*c/160, -R(14, 5)+13*c/6
    return a, b, P, Q, B0, B1, B20, e


def L(g):
    return -R(1, 10)-11*g/20


def U(g):
    return R(1, 25)+g/10+6*g**4/5


def envelope():
    s, g, theta = variables()
    c = Polynomial(Number(0, 1))
    a, b, P, Q, B0, B1, B20, e = constants(c)
    w = theta*(1-theta)
    B2 = B20+e*w
    B3 = -25*c/128-c*(theta+R(1, 8))*w
    C = 7*c/32+c*w/2
    T = c+R(1, 2)-s*(a*g+b)+s*s*(C*g*g+P*g+Q)
    T += s**3*(B0+B1*g+B2*g*g+B3*g**3)
    return T+s**4*L(g), T+s**4*U(g)


def depth_sums(t):
    """Row j contains the coefficients of T_j(x), in ascending powers of x."""
    rows = []
    for j in range(11):
        p = [Polynomial(0)]*(j+1)+[Polynomial(1)]
        for i in range(j):
            weight = (-1)**(j-i)*comb(j+1, i)*t**(j-i)
            for k, v in enumerate(rows[i]):
                p[k] -= weight*v
        rows.append([v/(j+1) for v in p])
    return rows


def trial():
    """The two trial-vector fractions, after setting t = g*s."""
    s, t, theta = variables()
    c = Polynomial(Number(0, 1))
    J = 1+s*t
    inv_lambda = 12*c-6
    h0 = -R(4, 15)+12*c/5
    f = [c*(1+3*t/4)+s*h0, Polynomial(1), s*c*inv_lambda, s*inv_lambda/3]
    rows = depth_sums(t)
    arms = []
    for ell in [1-theta*t, 1+(1-theta)*t]:
        arms.append([sum(v*ell**i for i, v in enumerate(p)) for p in rows])
    M = [(1-theta)*x+theta*y for x, y in zip(*arms)]
    A = s*t*f[0]+sum(v*M[i] for i, v in enumerate(f))
    B = sum(v*M[i+1] for i, v in enumerate(f))
    V = 2*(J*M[1]-s*M[2])
    Z = s*t*f[0]**2+sum(x*y*M[i+j] for i, x in enumerate(f)
                        for j, y in enumerate(f))
    X, Y = s*t*f[0]*B, s*t*B*B
    for weight, T in zip([1-theta, theta], arms):
        # G(x) = B + Ax - 2s sum f_j (xT_j(ell)-xT_j(x)+T_{j+1}(x)).
        G = [B, A]+[Polynomial(0)]*4
        for j, u in enumerate(f):
            G[1] -= 2*s*u*T[j]
            for k, v in enumerate(rows[j]):
                G[k+1] += 2*s*u*v
            for k, v in enumerate(rows[j+1]):
                G[k] -= 2*s*u*v
        X += weight*sum(x*y*T[i+j] for i, x in enumerate(G)
                        for j, y in enumerate(f))
        Y += weight*sum(x*y*T[i+j] for i, x in enumerate(G)
                        for j, y in enumerate(G))

    def substitute(p):
        return Polynomial({(i+j, j, k): v for (i, j, k), v in p.terms.items()})

    return tuple(substitute(p) for p in (J*X, V*Z, J*Y, V*X))


def certificate():
    lo, ld, hi, hd = trial()
    lower, upper = envelope()
    for name, poly, deg, expected in (
            ("lower", lo-ld*lower, (17, 13, 13), 2744),
            ("upper", hd*upper-hi, (20, 16, 15), 4624)):
        require(poly.degrees() == deg, name, poly.degrees())
        print(name, "multidegree", deg)
        base = transform(poly, 0, R(0), R(1, 26))
        base = transform(base, 1, R(1, 5), R(9, 10))
        for half in (0, 1):
            result = transform(base, 2, R(half, 2), R(half+1, 2))
            for index, v in result.terms.items():
                require(v.sign() > 0, name, half, index, v)
            require(len(result.terms) == expected)
            print(f"  theta in [{half}/2,{half+1}/2], {expected} positive coefficients")


# Part II. Cover the entire infinite region by rational interval tests.
D = 10**11


class Interval:
    """Endpoints a/D and b/D. Arithmetic always rounds outwards."""

    def __init__(self, x, y=None):
        if y is not None:
            self.a, self.b = x, y
        elif isinstance(x, Interval):
            self.a, self.b = x.a, x.b
        elif isinstance(x, int):
            self.a = self.b = x*D
        else:
            x = R(x)
            self.a = (x.numerator*D)//x.denominator
            self.b = -((-x.numerator*D)//x.denominator)
        require(self.a <= self.b, self.a, self.b)

    def __repr__(self):
        return f"[{self.a},{self.b}] / {D}"

    def __neg__(self):
        return Interval(-self.b, -self.a)

    def __add__(self, x):
        x = Interval(x)
        return Interval(self.a+x.a, self.b+x.b)

    __radd__ = __add__

    def __sub__(self, x):
        return self+(-Interval(x))

    def __rsub__(self, x):
        return Interval(x)-self

    def __mul__(self, x):
        x = Interval(x)
        p = [self.a*x.a, self.a*x.b, self.b*x.a, self.b*x.b]
        return Interval(min(p)//D, -((-max(p))//D))

    __rmul__ = __mul__

    def __truediv__(self, x):
        x = Interval(x)
        require(x.a > 0, x)
        return self*Interval(D*D//x.b, -((-D*D)//x.a))

    def __rtruediv__(self, x):
        return Interval(x)/self

    def __pow__(self, n):
        return Interval(1) if not n else self*self**(n-1)

    def split(self):
        x = (self.a+self.b)//2
        require(self.a < x < self.b)
        return Interval(self.a, x), Interval(x, self.b)


c = Interval(57735026918, 57735026920)
require(3*c.a*c.a < D*D < 3*c.b*c.b)
a, b, P, Q, B0, B1, B20, e = constants(c)
require(B1.b < 0 and B20.b < 0 and e.b < 0)


def w(t):
    require(0 <= t.a <= t.b <= D)
    v = t*(1-t)
    return Interval(max(0, v.a), min(D//4, v.b))


def C(t):
    return 7*c/32+c*w(t)/2


def B2(t):
    return B20+e*w(t)


def B3(t):
    return -25*c/128-c*(t+R(1, 8))*w(t)


def increment(s, g, theta):
    """A lower bound for (F(N+1,m)-F(N,m))/(s^3*g^2)."""
    r = 1+g*s*s
    y = 1-2*theta-s
    z = theta+s
    z = Interval(z.a, min(D, z.b))
    require((g/r).a >= D//5 and (g/r).b <= 9*D//10)
    return (a/r+c*y/(2*r**2)-C(theta)*g*s*(r+1)/r**2-P*s/r
            +s*(e*y-c*g*((theta+R(1, 8))*y+w(z)))
            +s*(L(g)-U(g))/(g*g))


def competitor(s, g, theta, d):
    """Test if m+d is already better than m at the same N."""
    r = 1+d*s
    v = g*r*r
    if v.a < D//5 or v.b > 9*D//10:
        return False
    z = theta-d/(g*r)
    if z.a//D != z.b//D:
        z = Interval(0, D)
    else:
        z = Interval(z.a % D, z.b % D)
    gap = (d*(b/r-a*g)+g*g*(r*r*C(z)-C(theta))+Q*(1/(r*r)-1)
           +s*(B0*(1/r**3-1)+g*B1*(1/r-1)
               +g*g*(r*B2(z)-B2(theta))+g**3*(r**3*B3(z)-B3(theta)))
           +s*s*(L(v)/r**4-U(g)))
    return gap.a > 0


def infinite():
    leaves = {}
    excluded = depth_max = 0

    def cover(s, g, theta, depth):
        nonlocal excluded, depth_max
        depth_max = max(depth, depth_max)
        if s.a+theta.a > D:
            excluded += 1
            return
        if increment(s, g, theta).a > 0:
            way = 0
        else:
            for d in (1, -1, 2, -2, 3, -3, 4, -4, 5, -5):
                if competitor(s, g, theta, d):
                    way = d
                    break
            else:
                require(depth < 30, s, g, theta)
                box = [s, g, theta]
                weights = [5, 8, 1]
                i = max(range(3), key=lambda k: (box[k].b-box[k].a)*weights[k])
                for child in box[i].split():
                    parts = box.copy()
                    parts[i] = child
                    cover(*parts, depth+1)
                return
        leaves[way] = leaves.get(way, 0)+1

    cover(Interval(0, (D+109)//110), Interval(22*D//100, 85*D//100),
          Interval(0, D), 0)
    print(f"m >= 110: {sum(leaves.values())} certified boxes, {excluded} empty,"
          f" maximum depth {depth_max}")
    print("  Counts for d=-5 to 5 (0 for increment):",
          [leaves.get(i, 0) for i in range(-5, 6)])
    require(sum(leaves.values()) == 468 and depth_max == 22)


# Part III. Integer comparison of the finite cases.
def window(N):
    """All integers in the strict arm window (0.47 sqrt(N), 0.92 sqrt(N))."""
    return range(1+isqrt(2209*N//10000), 1+isqrt((8464*N-1)//10000))


SCALE = 10**25


def rounded(poly, side):
    """Lower bounds for side=1, upper bounds for side=-1.

    Multiply each coefficient by SCALE, then round outwards. Store
    the exponents after multiplication of the monomial by m^4 N^4,
    with j representing the power N^(4-j).
    """
    z = isqrt(SCALE**2//3)
    require(3*z*z < SCALE*SCALE < 3*(z+1)**2)
    out = []
    for (i, j, k), coefficient in poly.terms.items():
        x, y = coefficient.a, coefficient.b
        endpoint = x*SCALE+y*(z+int(side*y > 0))
        h = side*((side*endpoint.numerator)//endpoint.denominator)
        require(4+2*j-i-k >= 0 and j <= 4)
        out.append((4+2*j-i-k, j, k, h))
    return out


rounded_pair = [rounded(poly, 1-2*i) for i, poly in enumerate(envelope())]


@lru_cache(None)
def prepare(m, r):
    out = []
    for poly in rounded_pair:
        row = [0]*5
        for i, j, k, coefficient in poly:
            row[j] += m**i*r**k*coefficient
        out.append(tuple(row))
    return tuple(out)


def value(p, N):
    a0, a1, a2, a3, a4 = p
    return (((a0*N+a1)*N+a2)*N+a3)*N+a4


def shortlist(N):
    """The denominator of each stored numerator is SCALE*m^4*N^4."""
    best, win = 0, 0
    data = []
    for m in window(N):
        require(m >= 26 and N <= 5*m*m and 10*m*m <= 9*N)
        p, q = prepare(m, N % m)
        v = value(p, N)
        d = m**4
        if not win or v*win**4 > best*d:
            best, win = v, m
        if m < 110:
            data.append((m, value(q, N), d))
    require(win > 0)
    return best, win, [(m, v) for m, v, d in data if v*win**4 >= best*d]


def late():
    maxN = (109**2*10000-1)//2209
    require(maxN == 53784)
    total = retained = refined = 0
    current = shortlist(3146)
    for N in range(3146, maxN+1):
        candidates = current[2]
        current = shortlist(N+1)
        new, winner, _ = current
        total += len(window(N))
        retained += len(candidates)
        for m, upper in candidates:
            if upper*(N+1)**4*winner**4 < new*N**4*m**4:
                continue
            refined += 1
            require(bounds(N+1, m, 4)[1] < bounds(N+2, winner, 4)[0], N, m, winner)
    print(f"3146 <= N <= {maxN}: {total} spiders, {retained} retained, {refined} refined")
    require((total, retained, refined) == (3689206, 25208, 363))


def early():
    """Determine every adjacent comparison from n=2 through n=3146."""
    previous = (R(1), R(1))  # order two
    prev_m = None
    total = refined = changes = 0
    decreases = []
    for N in range(2, 3147):
        if N < 299:
            options = range(2, N+1)
        elif N < 900:
            options = range(2, (N-1)//11+1)
        else:
            options = window(N)
        data = {m: bounds(N+1, m, 1) for m in options}
        target = max(low for low, _ in data.values())
        finals = {m: bounds(N+1, m, 16) for m, (_, hi) in data.items() if hi >= target}
        win = max(finals, key=lambda m: finals[m][0])
        lo, hi = finals[win]
        require(lo >= target and all(v < lo for m, (_, v) in finals.items() if m != win),
                N, win)
        total += len(data)
        refined += len(finals)
        if hi < previous[0]:
            # The preceding tree has exactly N vertices.
            decreases.append(N)
            changes += int(win != prev_m)
        else:
            require(lo > previous[1], N)
        if N in (3145, 3146):
            expected = {3145: 6902199510749963368, 3146: 6902197222464136853}[N]
            require(win == 38 and expected < 10**20*(1-1/lo)
                    and 10**20*(1-1/hi) < expected+1, N, win)
            print(f"n={N+1}, m={win}, 10^20 E in ({expected}, {expected+1})")
        previous, prev_m = (lo, hi), win

    groups = groupby(enumerate(decreases), key=lambda p: p[1]-p[0])
    runs = [[n for _, n in g] for key, g in groups]
    lengths = [sum(len(row) == k for row in runs) for k in range(1, 5)]
    print(f"2 <= n <= 3146: {total} spiders, {refined} refined")
    print(f"Decreases: {len(decreases)}, including {changes} changes of arm count")
    print("Runs of lengths 1 to 4:", lengths)
    print("Run endpoints, inclusive, in vertex counts:")
    print(", ".join(f"{r[0]}-{r[-1]}" if len(r) > 1 else str(r[0]) for r in runs))
    require(len(decreases) == 200 and changes == 26 and lengths == [31, 51, 21, 1])
    require(decreases[0] == 84 and decreases[-1] == 3146)
    require([r for r in runs if len(r) >= 4] == [[1702, 1703, 1704, 1705]])


if __name__ == "__main__":
    certificate()
    infinite()
    late()
    early()
    print("All exact checks passed.")

