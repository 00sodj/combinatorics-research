"""Exact finite checks for A sharp spectral error bound for greedy trees.

Python >= 3.9, standard library only.  Examples:
    python check_ordinary.py           # all degree sequences through order 35
    python check_ordinary.py 45        # the longer run used for the report
These are finite tests. The article does not rely on them.
"""
from argparse import ArgumentParser


def partitions(total, cap):
    if total == 0:
        yield ()
    for k in range(min(total, cap), 0, -1):
        for tail in partitions(total-k, k):
            yield (k,) + tail


def parents(parts):
    """Rooted at 0. parts = nonzero entries of the sorted degree list minus 1."""
    return [-1] + [i for i, x in enumerate(parts) for _ in range(x + (i == 0))]


def stats(p):
    n = len(p)
    a = [1]*n
    for j in range(n-1, 0, -1):
        a[p[j]] += a[j]
    r = [sum(a[1:])]
    for j in range(1, n):
        r.append(r[p[j]] + n - 2*a[j])
    w = sum(z*(n-z) for z in a[1:])
    assert sum(r) == 2*w
    return a, r, w


def test(p):
    n = len(p)
    a, r, w = stats(p)
    assert r == sorted(r) and a == sorted(a, reverse=True) and 2*a[1] <= n
    assert (n+1)*r[-1] <= 3*w
    # Row sums dominate the partial sums of the stated progression.
    t = 0
    for k in range(1, n):
        t += r[k-1]
        assert n*n*t > k*(n+k)*w
    # 12 V <= R^2 (1-1/n^2).
    assert 3*n*n*(n*sum(z*z for z in r) - 4*w*w) <= (n*n-1)*w*w
    if n <= 18:
        # Insert a new vertex on each edge explicitly. Reorder the edge
        # children first, so every parent still has a smaller index.
        gains = 0
        for e in range(1, n):
            par = p[:e] + [p[e], e] + [s+(s >= e) for s in p[e+1:]]
            gains += stats(par)[2] - w
        assert gains == 3*w
        for k in range(1, n):
            b, _, wk = stats(p[:k])
            b += [0]*(n-k)
            lhs = k*(n*n*sum(r[:k]) - k*(n+k)*w)
            rhs = n**3*wk - k**3*w + n*sum((n*b[j]-k*a[j])**2 for j in range(1,n))
            assert lhs == rhs
            assert (n**3-n)*wk >= (k**3-k)*w


def witness(lengths, rule):
    """Compute by summing distances directly, independently of the cut formula."""
    points = [(0, 0, 0)] + [(arm, l, j) for arm, l in enumerate(lengths, 1)
                             for j in range(1, l+1)]
    n = len(points)
    f = [rule(l, j) for arm, l, j in points]
    q = u = 0
    for i, (a, _, x) in enumerate(points):
        for j, (b, _, y) in enumerate(points):
            d = abs(x-y) if a == b else x+y
            q += d*f[i]*f[j]
            u += d
    norm = sum(z*z for z in f)
    return n, q, norm, u, 47*n*q-50*u*norm


def short_arms(a, b):
    n = 2*a+b+1
    v = 3*a+b
    rows = [v]+[v+n-2]*b+[v+n-4]*a+[v+2*n-6]*a
    u = sum(rows)
    z = sum(t*t for t in rows)
    x, y = a-1, b-1
    poly = (36+108*x+73*x*x+20*x**3+20*x**4
            +(44+70*x+58*x*x+28*x**3)*y
            +(21+36*x+17*x*x)*y*y+(6+6*x)*y**3+y**4)
    assert u == 2*(v*(n-1)-2*a)
    assert 17*u*u-16*n*z == 4*poly > 0


def main(limit):
    if not __debug__:
        raise SystemExit("Run Python without -O so that assertions are enabled.")
    a = witness(4*[15]+4*[16], lambda l,j: 1100+(115-2*l)*j+j*j)
    b = witness([15]*9, lambda l,j: 10+j)
    print("n, f'Df, f'f, 1'D1, 47nQ-50UN")
    print(a)
    print(b)
    assert a == (125, 926981416192, 465242960, 234112, 67827552000)
    assert b == (136, 98458416, 46360, 271440, 148275072)
    for i in range(1,101):
        for j in range(1,101):
            short_arms(i, j)
    print("Short-arm polynomial: 10000 substitutions passed")
    total = prefixes = detailed = 0
    for n in range(2,limit+1):
        count = 0
        for part in partitions(n-2, n-2):
            p = parents(part) if n >= 3 else [-1, 0]
            test(p)
            count += 1
        total += count
        prefixes += count*(n-1)
        if n <= 18:
            detailed += count
        print(f"n={n:2}, degree sequences={count}, cumulative={total}", flush=True)
    print(f"PASS. {total} sequences, {prefixes} strict prefix comparisons.")
    print(f"Explicit edge subdivisions and cut identities on {detailed} sequences.")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("max_order", nargs="?", type=int, default=35)
    main(p.parse_args().max_order)

