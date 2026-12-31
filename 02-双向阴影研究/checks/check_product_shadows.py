"""Independent finite checks for product-shadows.tex.

Usage: python -I -B -S check_product_shadows.py
No project imports or external packages.
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, lcm, prod
from random import Random

if not __debug__:
    raise SystemExit("Assertions are required.")


def spectral(maxr):
    fall = [[factorial(n)//factorial(n-i) if i <= n else 0
             for i in range(maxr+1)] for n in range(2*maxr+1)]
    count = 0
    for r in range(1, maxr+1):
        for k, l in product(range(r+1), repeat=2):
            b, c, h = r-k+l, r+k-l, r-k-l
            for i in range(1, min(b, c)+1):
                num = sum((-1)**u*comb(i, u)*fall[r-k][i-u]*fall[r-l][i-u]
                          *fall[k][u]*fall[l][u] for u in range(i+1))
                den = fall[r][i]**2 * fall[b][i] * fall[c][i]
                assert num*num*b*c <= max(h*h, 1)*den
                if i == 1:
                    assert num*num*b*c == h*h*den
                count += 1
    return count


def subsets(n, k):
    return tuple(sum(1 << j for j in inds)
                 for inds in combinations(range(n), k))


def price(r, k, l):
    if k+l >= r:
        return Fraction(1)
    h, b, c = r-k-l, r-k+l, r+k-l
    p = Fraction(b*c-h*h, b*c+h*h)
    assert p >= Fraction(k+l, r)
    assert (p == Fraction(k+l, r)) == (k*l == 0)
    return p


def local(r):
    """Direct minimum image size among all source families of each size."""
    A = subsets(2*r, r)
    m = len(A)
    count = 0
    for k, l in product(range(r+1), repeat=2):
        B = subsets(2*r, r-k+l)
        p = price(r, k, l)
        neighbours = [sum(1 << i for i, y in enumerate(B)
                          if (x & ~y).bit_count() <= k) for x in A]
        best = [len(B)]*(m+1)

        def visit(start, size, image):
            z = image.bit_count()
            if z < best[size]:
                best[size] = z
            if z < len(B):
                for j in range(start, m):
                    visit(j+1, size+1, image | neighbours[j])
        visit(0, 0, 0)
        for a, b in enumerate(best):
            assert b*m*p.denominator >= len(B)*(
                a*p.denominator+p.numerator*min(a, m-a))
        count += 1 << m
    return count


def target_rows(ranks):
    """Enumerate the exact target for every depth vector and source tuple."""
    cubes = [subsets(2*r, r) for r in ranks]
    for depths in product(*(product(range(r+1), repeat=2) for r in ranks)):
        P = [price(r, *a) for r, a in zip(ranks, depths)]
        den = lcm(*(p.denominator for p in P))
        weighted = [int(p*den) for p in P]
        targets = [subsets(2*r, r-k+l) for r, (k, l) in zip(ranks, depths)]
        N = prod(map(len, targets))
        images = []
        for x in product(*cubes):
            images.append(sum(1 << j for j, y in enumerate(product(*targets))
                              if all((u & ~v).bit_count() <= dep[0]
                                     for u, v, dep in zip(x, y, depths))))
        yield den, weighted, N, images


def compress(fam, sizes):
    # Lex order on each middle layer pairs index a with size-1-a.
    for i in range(len(sizes)):
        groups = {}
        for a in fam:
            key = a[:i]+a[i+1:]
            groups[key] = groups.get(key, 0)+1
        fam = {key[:i]+(t,)+key[i:] for key, num in groups.items()
               for t in range(num)}
    return fam


def weights(fam, sizes):
    """Return 2^(d+1)*|F| times the weights of Section 8."""
    c = compress(fam, sizes)
    assert len(c) == len(fam)
    d = len(sizes)
    Q = 1 << d
    ans = [0]*d
    for low in product(*(range(s//2) for s in sizes)):
        tab = []
        for x in range(Q):
            point = tuple(low[i] if x >> i & 1 else sizes[i]-1-low[i]
                          for i in range(d))
            tab.append(int(point in c))
        H = [v-tab[Q-1-i] for i, v in enumerate(tab)]
        assert all(v+tab[Q-1-i] <= 1 for i, v in enumerate(tab))
        for S in range(1, Q):
            z = sum((-1)**((x & S).bit_count())*v for x, v in enumerate(H))
            ans[(S & -S).bit_length()-1] += z*z
    assert sum(ans) == 2*Q*len(fam)
    return ans


def products(ranks, sample=0):
    sizes = tuple(comb(2*r, r) for r in ranks)
    pts = tuple(product(*(range(v) for v in sizes)))
    m = len(pts)
    rows = list(target_rows(ranks))
    rng = Random(2097)
    if sample:
        words = (tuple(rng.randrange(3) for _ in range(m//2))
                 for _ in range(sample))
    else:
        words = product(range(3), repeat=m//2)
    count = 0
    for z in words:
        I = [i if a == 1 else m-1-i for i, a in enumerate(z) if a]
        if not I:
            continue
        W = weights({pts[i] for i in I}, sizes)
        mass = sum(W)
        for den, P, N, images in rows:
            B = 0
            for j in I:
                B |= images[j]
            assert B.bit_count()*m*den*(2 << len(ranks)) >= (
                N*(mass*den+sum(x*y for x, y in zip(P, W))))
        count += 1
    return count, count*len(rows)


if __name__ == "__main__":
    print("correlation squares through r=36", spectral(36))
    print("one-layer family and depth pairs through r=3",
          sum(local(r) for r in range(1, 4)))
    for R in [(1, 1), (1, 2), (1, 1, 1), (1, 1, 1, 1)]:
        print("all nonempty admissible", R, "families and rows", *products(R))
    for R in [(2, 2), (2, 3), (2, 2, 1)]:
        print("sample", R, "families and rows", *products(R, 200))
    print("PASS")
