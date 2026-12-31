"""Finite certificates for spider-all.tex, orders n >= 125.

Run python check_all.py with Python 3.9+ and the standard library.
Run python check_all.py quick to omit the enumeration of small-m trees.
All logical comparisons use integers or rational numbers. The dimension
three certificate checks whole cells by polynomial identities. No grid
sampling and no third-party libraries are used.
"""

from fractions import Fraction as R
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb
from sys import argv


def require(test, *details):
    if not test:
        raise ArithmeticError(details)


# Entry h-1 gives (minimum n, lower bound for the winning F, witness m)
# on the strip h <= H <= h+1.
LEVELS = [(125, R(50, 47), 8)]*4 + [
    (150, R(133, 125), 10),
    (175, R(213, 200), 10),
    (200, R(533, 500), 10),
    (230, R(2133, 2000), 10),
    (255, R(1067, 1000), 10),
    (300, R(427, 400), 10)]


def spider_product(n, m, x):
    """All vertices are numbered from zero. An arm is an index progression."""
    total = sum(x)
    y = [0]*n
    y[0] = sum((1+(i-1)//m)*x[i] for i in range(1, n))
    for r in range(1, m+1):
        mass, value = sum(x[r::m]), y[0]
        for i in range(r, n, m):
            value += total-2*mass
            y[i] = value
            mass -= x[i]
    return y


def dot(x, y):
    return sum(u*v for u, v in zip(x, y))


def witnesses():
    """Newton coefficients of the degree-at-most-12 Rayleigh differences."""
    print("Minimum positive Newton coefficient for each witness")
    for n0, F0, m in dict.fromkeys(LEVELS):
        low = []
        for first in range(n0, n0+m):
            values = []
            for j in range(14):
                n = first+m*j
                r = spider_product(n, m, [1]*n)
                x = spider_product(n, m, r)
                y = spider_product(n, m, x)
                values.append(F0.denominator*n*dot(x, y)-F0.numerator*sum(r)*dot(x, x))
            coefficients = [sum((-1)**(k-i)*comb(k, i)*values[i] for i in range(k+1))
                            for k in range(14)]
            require(coefficients[13] == 0 and min(coefficients[:13]) > 0,
                    first, coefficients)
            low.extend(coefficients[:13])
        print(f"n >= {n0}, m = {m:2d}, F > {F0}:  {min(low)}")


def long_arms():
    """Rational upper and lower bounds used in the three-case table."""
    print("Long-arm inequalities")
    F0 = R(427, 400)
    require(F0*(1+12*(F0-1)**2)-1 > R(1, 8))
    U = R(47, 100)
    require(1/(2*F0) < U)
    for m, H, b, L, eta, omega in [
            (4, 42, 3, R(5, 4), R(116, 100), R(24, 100)),
            (8, 15, 4, R(11, 10), R(1, 4), R(54, 100)),
            (20, 11, 5, R(104, 100), R(77, 1000), R(79, 100))]:
        # m,H here are the lower bounds for one row. The ratio g/m <= 1/b.
        d = R(1, 2)-(1+R(1, H))/m
        require(omega <= 2*d*d*m/(m*d+1))
        require(eta >= (1+R(3, H))/(m-3-R(3, H)))
        mu = 1-R(81, 100*m)-R(228, 100*b*(H+1))-R(1, 100)
        require(1/(F0*mu) <= L and 2*U <= L)
        bound = L*(1+eta)+U/m+U*U/(4*L*omega)+L*L/(300*omega)
        require(bound < R(H-1, 8))
        print(f"m >= {m:2d}, H >= {H}:  {bound} < {R(H-1, 8)}")


def clip(vertices, f):
    """Intersect a closed polygon with f >= 0. Retain segments and points."""
    if not vertices:
        return []
    out = []
    p, u = vertices[-1], f(*vertices[-1])
    for q in vertices:
        v = f(*q)
        if u*v < 0:
            out.append(tuple((u*y-v*x)/(u-v) for x, y in zip(p, q)))
        if v >= 0:
            out.append(q)
        p, u = q, v
    return out


def lines(g, h):
    """Each case takes the maximum of one or two affine bounds on p_1."""
    C = 2-R(1, 2**(g-1))
    if h == 1 and g in (2, 3):
        B = 2-R(1, 2**(g-2))
        for t in (2, 3, 4):
            yield (lambda H, J, t=t: t*J/(t+B),
                   lambda H, J, t=t: J+1-H if t == 4 else (1+(t-1)*(J+1-H))/t)
    elif h == 1 and g >= 2:
        yield (lambda H, J: J/C, lambda H, J: J+1-H)
    else:
        yield (lambda H, J: J/C,)


def triangles(g):
    """Give coordinates (H,J,p) on the graph of the active affine bound."""
    C = 2-R(1, 2**(g-1))
    for h in range(1, 11):
        for e in range(max(0, h-2), h+1):
            for bounds in lines(g, h):
                for f in bounds:
                    vertices = [(R(h), R(0)), (R(h+1), R(0)),
                                (R(h+1), C), (R(h), C)]
                    vertices = clip(vertices, lambda H, J: H-J-e)
                    vertices = clip(vertices, lambda H, J: e+1+J-H)
                    vertices = clip(vertices, lambda H, J: J-f(H, J))
                    vertices = clip(vertices, lambda H, J: 1-f(H, J))
                    for other in bounds:
                        if other is not f:
                            vertices = clip(vertices, lambda H, J: f(H, J)-other(H, J))
                    if vertices and len(vertices) < 3:
                        vertices.extend([vertices[-1]]*(3-len(vertices)))
                    for i in range(2, len(vertices)):
                        tri = vertices[0], vertices[i-1], vertices[i]
                        yield h, e, tuple((x, y, f(x, y)) for x, y in tri)


@lru_cache(maxsize=None)
def moments(g, h, e, H, J, p):
    """Linear statistics of the extremal level profile at a vertex."""
    early = [(J-p)*R(2**j, 2**(g-1)-1) for j in range(g-1)]
    w = early+[p]+[R(1)]*e+[H-J-e]
    require(min(w) >= 0 and sum(w) == H and 0 <= p <= 1, g, h, H, J, p)
    ell = g+e
    I = list(range(1, ell+2))
    A = [i*(2*ell+1-i) for i in I]
    T = dot(w, I)
    TA = dot(w, A)
    T2 = dot(w, [i*i for i in I])
    TIA = dot(w, [i*a for i, a in zip(I, A)])
    TAA = dot(w, [a*a for a in A])
    S = (h+1)*(H-R(h, 2))
    C = R(h*(h+1)*(2*h+1), 6)+(H-h)*(h+1)**2
    a = S+T
    b = 2*((h+1)*(S-T)-C)
    return H, w[0], T, TA, T2, TIA, TAA, (a, b-a, -b)


def polynomials(data, z):
    """Coefficients in increasing powers of 1/n of H*M_lower and H*V_upper."""
    H, p, T, TA, T2, TIA, TAA, M = data
    a = T2-2*z*T+H*z*z-p/4
    b = 2*(z*TA-TIA)
    V = [a+H/4, b-a+H*(z*z+R(7, 4)), TAA-b, -TAA]
    return H, M, V


def positive(first, second, cutoff, n0):
    """Certify every Bernstein coefficient of one pair of vertices."""
    H1, M1, V1 = first
    H2, M2, V2 = second
    p = [R(0)]*5
    for i, a in enumerate(M1):
        for j, b in enumerate(M2):
            p[i+j] += 2*cutoff*a*b
    for i in range(4):
        p[i] -= H1*V2[i]+H2*V1[i]
    d = [p[i]/(n0**i*comb(4, i)) for i in range(5)]
    return all(sum(comb(k, i)*d[i] for i in range(k+1)) > 0 for k in range(5))


def bisect(v):
    """Split the longest side in the lifted coordinates (H,J,p)."""
    edges = [(v[i], v[(i+1)%3], v[(i+2)%3]) for i in range(3)]
    p, q, r = max(edges, key=lambda w: sum((x-y)**2 for x, y in zip(w[0], w[1])))
    t = tuple((a+b)/2 for a, b in zip(p, q))
    return (p, t, r), (q, t, r)


def certify(g, h, e, vertices, cutoff, n0, depth=0):
    data = [moments(g, h, e, *p) for p in vertices]
    a = R(1, 2*n0)
    z = (1-a)*sum(T-a*TA for _, _, T, TA, *_ in data)/sum(x[0] for x in data)
    if g >= 2:
        z = max(z, R(5, 3), g-R(1, 2))
    entries = [polynomials(x, z) for x in data]
    if all(positive(x, y, cutoff, n0) for x, y in combinations_with_replacement(entries, 2)):
        return 1, depth
    require(depth < 24, "uncertified triangle", g, h, e, vertices)
    left, right = bisect(vertices)
    u, i = certify(g, h, e, left, cutoff, n0, depth+1)
    w, j = certify(g, h, e, right, cutoff, n0, depth+1)
    return u+w, max(i, j)


def geometry():
    print(" g    initial    certified    maximum depth")
    all_leaves = all_regions = 0
    for g in range(1, 30):
        total = top = initial = 0
        for h, e, v in triangles(g):
            n0, F0, _ = LEVELS[h-1]
            n0 = max(n0, 3*2**(g-1))
            initial += 1
            leaves, depth = certify(g, h, e, v, F0*(F0-1), n0)
            total += leaves
            top = max(top, depth)
        all_leaves += total
        all_regions += initial
        print(f"{g:2d} {initial:10d} {total:12d} {top:12d}")
    print(f"Total initial triangles {all_regions}, certified triangles {all_leaves}")


def edges(n, m, parts):
    """The branching degrees in decreasing order are 2+parts[i]."""
    groups = [i for i, c in enumerate(parts) for _ in range(1+c)]
    return [-1, 0]+groups+list(range(len(parts), n-m))


def image(parent, x):
    """Distance matrix product by edge cuts, including the root."""
    n = len(parent)
    sub = x.copy()
    for i in range(n-1, 0, -1):
        sub[parent[i]] += sub[i]
    y = [sum(sub[1:])]
    for i in range(1, n):
        y.append(y[parent[i]]+sub[0]-2*sub[i])
    return y


@lru_cache(maxsize=None)
def branching(s, b):
    """All partitions of s with largest part <= b."""
    if s == 0:
        return [()]
    return [(k,)+row for k in range(1, min(s, b)+1) for row in branching(s-k, k)]


def spider_bounds(n, m):
    y = spider_product(n, m, [1]*n)
    total = sum(y)
    for _ in range(24):
        x = y
        y = spider_product(n, m, x)
    # The Rayleigh quotient is a lower bound. The largest component
    # ratio is an upper bound. No convergence estimate is required.
    lower = R(n*dot(x, y), total*dot(x, x))
    upper = max(R(n*b, total*a) for a, b in zip(x, y))
    return lower, upper


def check_order(n):
    H = max(h+1 for h, (n0, _, _) in enumerate(LEVELS, 1) if n >= n0)
    m0 = (n-2)//H
    bounds = {m: spider_bounds(n, m) for m in range(2, m0+1)}
    best = max(bounds, key=lambda m: bounds[m][0])
    target, upper = bounds[best]
    require(all(hi < target for m, (_, hi) in bounds.items() if m != best),
            "overlapping spider bounds", n)
    require(target > max(F for n0, F, _ in LEVELS if n0 <= n), "weak target", n)
    c = 1+target*(target-1)
    A, B = c.numerator, c.denominator
    tests = extra = 0
    ones = [1]*n
    for m in range(4, m0+1):
        for parts in branching(m-2, m-2):
            if len(parts) == 1 or len(parts) > n-m:
                continue
            tests += 1
            p = edges(n, m, parts)
            y = image(p, ones)
            total = sum(y)
            if n*B*sum(a*a for a in y) < A*total*total:
                continue
            extra += 1
            for _ in range(24):
                x = y
                y = image(p, x)
            require(all(n*b*target.denominator < total*a*target.numerator
                        for a, b in zip(x, y)), "overlap", n, m, parts)
    print(f"{n:3d} {m0:7d} {best:7d} {tests:10d} {extra:8d}", flush=True)
    return tests, extra, target, upper


def finite():
    print("  n   max m  winner nonspiders  refined")
    results = [check_order(n) for n in range(125, 300)]
    print("Totals: %d nonspiders, %d refined" %
          (sum(row[0] for row in results), sum(row[1] for row in results)))
    drops = []
    for n, (u, v) in enumerate(zip(results, results[1:]), 125):
        if u[2] > v[3]:
            drops.append(n)
        else:
            require(u[3] < v[2], "overlapping successive optima", n)
    print("Strict decreases from n to n+1:", drops)


if __name__ == "__main__":
    require(argv[1:] in ([], ["quick"]), "usage: python check_all.py [quick]")
    witnesses()
    long_arms()
    geometry()
    if len(argv) == 1:
        finite()
    print("All requested exact checks passed.")
