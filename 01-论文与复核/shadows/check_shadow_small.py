"""Certificate for unrestricted two-sided shadows when R-t+1 <= 6.

Python 3.10 or newer, standard library only. Run without -O.
All loops, including the two-variable Newton interpolation, are exact.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, groupby
from math import comb

if not __debug__:
    raise SystemExit("Assertions must be enabled.")


def families(r):
    """Every nonempty intersecting upset accepting no sign set of size <=2.

    A family is encoded as an integer whose bit x indicates membership of
    the sign set with mask x. Supersets of x have already been processed.
    """
    top = (1 << r)-1
    entries = []
    for x in range(top, 0, -1):
        if x.bit_count() >= 3:
            need = sum(1 << (x | (1 << i)) for i in range(r) if not x >> i & 1)
            entries.append((1 << x, 1 << (x ^ top), need))

    def visit(i, f):
        while i < len(entries):
            b, opposite, upper = entries[i]
            i += 1
            if not (f & opposite) and (f & upper) == upper:
                yield from visit(i, f | b)
        if f:
            yield f
    yield from visit(0, 0)


def colour_test(r):
    n = 1 << r
    missing = [sum(1 << x for x in range(n) if not x >> i & 1) for i in range(r)]
    opposite = [sum(1 << y for y in range(n) if not y & x) for x in range(n)]
    same = [sum(1 << y for y in range(n) if y & x in (x, y)) for x in range(n)]

    @lru_cache(maxsize=50000)
    def possible(remaining):
        # Each connected component has its colours forced up to a swap.
        original = remaining
        red = blue = 0
        while remaining:
            todo = remaining & -remaining
            red |= todo
            while todo:
                v = todo & -todo
                todo ^= v
                remaining ^= v
                j = v.bit_length()-1
                a, b = same[j], opposite[j]
                if v & blue:
                    a, b = b, a
                if a & blue or b & red:
                    return False
                a &= remaining
                b &= remaining
                red |= a
                blue |= b
                todo |= a | b
        # Check every successful certificate a second time on its edges.
        assert not (red & blue) and red | blue == original
        while original:
            v = original & -original
            original ^= v
            j = v.bit_length()-1
            mine, other = (red, blue) if v & red else (blue, red)
            assert not (mine & opposite[j] or other & same[j])
        return True

    def can_delete(f):
        return any(possible((f >> (1 << i)) & missing[i] & ~f) for i in range(r))

    return can_delete


def ways(d, r):
    """Nonpositive paths from -d to zero in d+2r steps."""
    return comb(d+2*r, r)-(comb(d+2*r, r-1) if r else 0)


def word_polynomial(m, x, size):
    """Values on the interpolation grid. The all-negative word is unused."""
    word = f"{x:0{m}b}"[::-1]
    assert "1" in word
    r, s = word.index("1"), word[::-1].index("1")
    middle = 1
    for _, run in groupby(word.strip("0")):
        middle *= ways(0, len(list(run)))
    return tuple(middle*ways(d, r)*ways(e, s) for d in range(size) for e in range(size))


def newton(row):
    out = []
    while row:
        out.append(row[0])
        row = [v-u for u, v in zip(row, row[1:])]
    return out


def nonnegative(values, size):
    # Nested finite differences give the coefficients in C(d,i) C(e,j).
    if min(values) < 0:
        return False
    a = [newton(values[i:i+size]) for i in range(0, len(values), size)]
    return all(min(newton(col)) >= 0 for col in zip(*a))


def projected_checker(m, active):
    """Certify the proper coordinate projections of exceptional upsets."""
    r = len(active)
    size = 3*(m-1)+1
    ambient = {x: [] for x in range(1, 1 << r)}
    for y in range(1, 1 << m):
        x = sum(((y >> j) & 1) << i for i, j in enumerate(active))
        if x:
            ambient[x].append(word_polynomial(m, y, size))
    polys = {x: tuple(map(sum, zip(*rows))) for x, rows in ambient.items()}

    @lru_cache(maxsize=None)
    def cell(labels, pattern):
        support = tuple(x for x in polys if x & labels == pattern)
        return support, tuple(map(sum, zip(*(polys[x] for x in support))))

    def test(f, labels, i, j):
        # With all 'labels' conditioned, prove alpha(i) + alpha(j) <= alpha(ij).
        cells = [cell(labels, a) for a in (i, j, i | j)]
        numerators, denominators = [], []
        for support, den in cells:
            nums = [polys[x] for x in support if f >> x & 1]
            numerators.append(tuple(map(sum, zip(*nums))) if nums else (0,)*(size*size))
            denominators.append(den)
        a, b, c = numerators
        A, B, C = denominators
        delta = [w*x*y-u*y*z-v*x*z for u, v, w, x, y, z in zip(a, b, c, A, B, C)]
        return nonnegative(delta, size)

    def project(f):
        top = (1 << r)-1
        bits = [1 << i for i in range(r)]
        for a, b in combinations(bits, 2):
            if not (f >> (top ^ a ^ b) & 1) and test(f, a | b, a, b):
                return 2
        for a, b, c in combinations(bits, 3):
            full = a | b | c
            if not (f >> full & 1):
                continue
            if all(test(f, full, x, y) for x, y in combinations((a, b, c), 2)):
                return 3
        return 0
    return project


if __name__ == "__main__":
    for r in range(3, 7):
        total = 0
        exceptions = []
        can_delete = colour_test(r)
        for f in families(r):
            total += 1
            if not can_delete(f):
                exceptions.append(f)
        print(f"r={r}: {total} families, {len(exceptions)} exceptions", flush=True)
        if not exceptions:
            continue
        for m in range(r, 7):
            hist = Counter()
            for active in combinations(range(m), r):
                project = projected_checker(m, active)
                for f in exceptions:
                    method = project(f)
                    hist[method] += 1
                    if not method:
                        print("unresolved", m, active, f, flush=True)
            print(f"m={m}, r={r}: projection counts {dict(hist)}", flush=True)
            assert hist[0] == 0
    print("All sign families certified.")

