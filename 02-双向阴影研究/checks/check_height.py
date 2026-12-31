"""Checks for Sharp deficits for exclusion at one height.

Run python -I -B -S check_height.py. No third-party dependencies.
The finite bridge checks use integers. The separate Gaussian checks use
floating-point arithmetic to test the algebra of the asymptotic formulae.
"""
from collections import Counter
from itertools import combinations
from math import comb, erfc, exp, log, log1p, pi, sqrt

if not __debug__:
    raise SystemExit("Please leave assertions enabled.")


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def atoms(n, s, k=0, l=0):
    """Histogram of the height at time s under a lift (k,l)."""
    u = n//2-k+l
    hist = {2*k+2*j-s: choose(s, j)*choose(n-s, u-j)
            for j in range(max(0, u+s-n), min(u, s)+1)}
    assert sum(hist.values()) == comb(n, u)
    return hist


def one_time(n, checks):
    m = n//2
    for s in range(1, n, 2):
        base = atoms(n, s)
        v = n-s
        for k in range(m+1):
            for l in range(m+1):
                law = atoms(n, s, k, l)
                vol = sum(law.values())
                assert n*sum(x*t for x, t in law.items()) == 2*(k*v+l*s)*vol
                neg = sum(t for x, t in law.items() if x < 0)
                checks["one-mark laws"] += 1
                for x, cnt in law.items():
                    if x > 0:
                        continue
                    num = (s+x-2*k)*(v+x-2*l)
                    den = (s-x+2*k+2)*(v-x+2*l+2)
                    assert law.get(x-2, 0)*den == cnt*num
                    assert num*(s-x+2)*(v-x+2) <= den*(s+x)*(v+x)
                    checks["left atom ratios"] += 1
                qa = qb = 0
                for x in sorted(z for z in base if z < 0):
                    qa += law.get(x, 0)
                    qb += base[x]
                    assert qa*sum(base.values()) <= 2*neg*qb
                    assert qa*sum(base.values()) <= vol*qb
                    checks["negative tail comparisons"] += 1


def two_times(n, checks):
    m = n//2
    total = comb(n, m)
    for s, t in combinations(range(1, n, 2), 2):
        joint = Counter()
        for a in range(s+1):
            for b in range(t-s+1):
                count = comb(s, a)*comb(t-s, b)*choose(n-t, m-a-b)
                if count:
                    joint[2*a-s, 2*(a+b)-t] += count
        assert sum(joint.values()) == total
        first, last = atoms(n, s), atoms(n, t)
        for z, size in first.items():
            one = sum(y*c for (x, y), c in joint.items() if x == z)
            two = sum(y*y*c for (x, y), c in joint.items() if x == z)
            assert one*(n-s) == size*z*(n-t)
            assert n*(size*two-one*one) <= 2*t*(n-t)*size**2
            checks["conditional moments"] += 1
        for i in (x for x in first if x > 0):
            high = sum(ct for x, ct in first.items() if x >= i)
            for j in (x for x in last if x < 0):
                low = sum(ct for y, ct in last.items() if y <= j)
                opposite = sum(ct for (x, y), ct in joint.items()
                               if x >= i and y <= j)
                deficit = high*low-total*opposite
                assert deficit >= 0
                assert deficit**2*t*(n-s) <= (
                    high*(total-high)*low*(total-low)*s*(n-t))
                checks["opposite-event correlations"] += 1


def small_family(m, marks, cutoffs, checks):
    """Directly enumerate all sets and all lifted neighbourhoods.

    Small examples test the identities, without the asymptotic spacing.
    """
    n = 2*m
    masks = [(1 << t)-1 for t in marks]
    layers = [[] for _ in range(n+1)]
    for a in range(1 << n):
        layers[a.bit_count()].append(a)

    def heights(a, k):
        return [2*k+2*(a & z).bit_count()-t for z, t in zip(masks, marks)]

    family = []
    missing = 0
    for a in layers[m]:
        xs = heights(a, 0)
        low = any(x <= -h for x, h in zip(xs, cutoffs))
        high = any(x >= h for x, h in zip(xs, cutoffs))
        voters = xs if len(xs) % 2 else xs[:-1]
        vote = 2*sum(x > 0 for x in voters) > len(voters)
        if not low and (high or vote):
            family.append(a)
        missing += low and high
    assert 2*len(family)+missing == len(layers[m])
    assert all(any(x+y > 0 for x, y in zip(heights(a, 0), heights(b, 0)))
               for a in family for b in family)
    blocks = [[a for a in layers[m] if heights(a, 0)[j] > 0]
              for j in range(len(marks))]
    for k in range(m+1):
        for l in range(m+1):
            for b in layers[m-k+l]:
                xs = heights(b, k)
                if any((a & ~b).bit_count() <= k for a in family):
                    assert all(x > -h for x, h in zip(xs, cutoffs))
                for x, block in zip(xs, blocks):
                    assert (x > 0) == any(
                        (a & ~b).bit_count() <= k for a in block)
                    checks["literal neighbourhood comparisons"] += 1


def log_tail(z):
    """Natural log of a Gaussian upper tail, including the far tail."""
    if z < 12:
        return log(erfc(z/sqrt(2))/2)
    term, scale = 1.0, 1.0
    for j in range(1, 15):
        term *= -(2*j-1)/(z*z)
        scale += term
    return -z*z/2-log(z)-log(2*pi)/2+log(scale)


def invert(increasing, lo, hi, value):
    assert increasing(lo) <= value <= increasing(hi)
    for _ in range(90):
        mid = (lo+hi)/2
        if increasing(mid) < value:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2


def constants(window):
    C = (sqrt(window)+1/sqrt(window))/2
    c = 1/(C-1)
    B, b = 1+c, (1+c)**2
    K = (1-1/C)*C**(-c)
    P, R = b-c*c, 2-c*c
    y0 = log(C)/C
    y = log1p(C*R/(R+P*c))/C

    def A(z):
        return (exp(-B*z)-exp(-C*B*z))/K

    def a(z):
        return (exp(-z)-exp(-(C+1)*z))/K

    def optimal_x(z):
        return (P*a(z)/(R*exp(c*z)))**(1/(R-P))

    def mass(x, z):
        return (x**b*A(z)-x*x)/(x**(c*c)*exp(-c*z))

    x = optimal_x(y)
    maximum = (1-P/R)*a(y)*x**P
    assert abs(mass(x, y)-maximum) < 1e-12
    assert abs(A(y0)-1) < 1e-12
    assert 0 < x < 1 and 0 < maximum < 1
    # A separate grid for the optimizing drift and base threshold.
    for j in range(1, 10001):
        z = y0*j/2000
        assert A(z) <= 1+1e-12
        assert mass(optimal_x(z), z) <= maximum+1e-12
        assert mass(j/10000, y) <= maximum+1e-12
    print("W =", window)
    print(" (C,c,b,K) =", C, c, b, K)
    print(" powers in deficit =", -2*b/(2-b), (b-1)/(2-b))
    print(" powers in forced mass =", -2*P/(2-b), P/(2*(2-b)))
    print(" optimal x,y,mass constant =", x, y, maximum)

    # Independent Gaussian evaluation of the limiting expression with
    # scaled cost D/g = x^2, separately from the finite integer tests.
    for log_r in (10, 1000, 100000, 10000000):
        h = invert(lambda z: log(z)+(2-b)*z*z/2, 1, 4*sqrt(log_r),
                   log(B/(sqrt(2*pi)*K))+2*log_r)
        log_p = log_tail(h)
        log_g, log_u = 2*(log_r+log_p), log_tail(c*h)
        H = invert(lambda z: -log_tail(z), h, 2*h, -log_p-log(x))
        v = c*H+y/H
        q = exp(log_tail(H+v)-log_g)
        e = exp(log_tail(C*v)-log_g)
        d = exp(log_tail(v)-log_u)
        logcost = log_g + 2*log(x)
        ratio = (q-x*x-(1-exp(logcost))*e)/(d-e*exp(log_g-log_u))
        print(" log r =", log_r, "scaled Gaussian mass =", ratio)
    assert abs(ratio-maximum) < 1e-6


if __name__ == "__main__":
    checks = Counter()
    for n in range(2, 35, 2):
        one_time(n, checks)
        two_times(n, checks)
    small_family(5, [1, 5, 9], [1, 3, 1], checks)
    small_family(6, [3, 5, 7, 9], [3, 3, 5, 3], checks)
    for label, value in checks.items():
        print(label, value)
    for W in (2**20, 2**24, 2**32):
        constants(W)
    print("PASS")
