"""Exact tests for products with just one self-dual side.

Run python -I -B -S check_half_join.py in the script's directory.
The program uses only the standard library.
"""
from functools import lru_cache
from itertools import combinations
from math import comb

if not __debug__:
    raise SystemExit("Enable assertions.")


@lru_cache(None)
def upsets(n):
    if n == 0:
        return 0, 1
    k = 1 << (n-1)
    return tuple(a | (b << k) for b in upsets(n-1)
                 for a in upsets(n-1) if a & ~b == 0)


@lru_cache(None)
def sides(n, dual):
    N = 1 << n
    result = []
    for a in upsets(n):
        if not a:
            continue
        if all((a >> j & 1)+(a >> (N-1-j) & 1) <= 1
               for j in range(N//2)):
            if not dual or a.bit_count() == N//2:
                result.append(tuple(j for j in range(N) if a >> j & 1))
    sizes = (0, 1, 2, 4, 12, 81) if dual else (0, 1, 3, 11, 80, 2645)
    assert len(result) == sizes[n]
    return result


def catalogue(m):
    """Group *literal* walks by signs and ordered zero positions."""
    result = {}
    for up in combinations(range(2*m), m):
        a = sum(1 << i for i in up)
        height = word = 0
        zero = [0]
        for t in range(2*m):
            height += 1 if a >> t & 1 else -1
            if t % 2 == 0:
                word |= (height > 0) << (t//2)
            elif height == 0:
                zero.append(t//2+1)
        key = word, tuple(zero)
        result[key] = result.get(key, 0)+1
    assert sum(result.values()) == comb(2*m, m)
    return result


def encode(c):
    """Polynomial evaluation at 2^40, constant coefficient first."""
    y = 0
    for z in reversed(c):
        y = (y << 40)+z
    return y


def cut_rows(m, s, cat):
    N = comb(2*m, m)
    K = (m+1)**2
    old = [0]*(1 << m)
    diff = [[0]*K for _ in old]
    active = [0]*K
    for (w, zeros), count in cat.items():
        old[w] += count
        left = [(1 << min(z for z in zeros if z >= i))-1 for i in range(m+1)]
        right = [(1 << m)-(1 << max(z for z in zeros if z <= m-h))
                 for h in range(m+1)]
        j = 0
        for l in left:
            for r in right:
                mask = l | r
                if mask >> (s-1) & 1:
                    active[j] += count
                    diff[w][j] -= count
                    diff[w | mask][j] += count
                j += 1
    assert all(sum(col) == 0 for col in zip(*diff))
    active = encode(active)
    coeff = [N*encode(vec)-base*active for base, vec in zip(old, diff)]
    sentinel = encode([1 << 39]*K)
    assert N*N < (1 << 39)
    return coeff, sentinel

@lru_cache(None)
def sign_counts(n):
    table = [0]*(1 << n)
    for (word, zeros), weight in catalogue(n).items():
        table[word] += weight
    return tuple(table)


def profile(r, right):
    """Force j initial signs, then sample a fresh bridge on the remainder."""
    values = []
    for j in range(1, r+1):
        cnt = sign_counts(r-j)
        total = sum(c for w, c in enumerate(cnt)
                    if ((w << j) | ((1 << j)-1)) in right)
        values.append((total, sum(cnt)))
    return values


@lru_cache(None)
def extra_sides(r):
    dual = set(sides(r, True))
    return tuple(a for a in sides(r, False)
                 if a not in dual and all(2*x >= y for x, y in profile(r, a)))


def three_three():
    """The positive section has two disjoint three-bit disjunctions."""
    side = tuple(w for w in range(128)
                 if (w & 1 and w & 14 and w & 112) or w == 126)
    assert all(127-x not in side for x in side)
    assert all(x | (1 << j) in side for x in side for j in range(7))
    assert 15 not in side and 113 not in side
    prof = profile(7, side)
    assert prof[0] == (524, 924)
    assert all(2*x >= y for x, y in prof)
    return side


def prefix_test():
    side = tuple(w for w in range(1 << 10)
                 if ((w & 1) and ((w & 96) == 96 or (w & 640) == 640))
                 or (w & 1022) == 1022)
    assert all(1023-x not in side for x in side)
    assert all((x | (1 << j)) in side for x in side for j in range(10))
    coeffs = [2*x-y for x, y in profile(10, side)]
    assert coeffs == [756, 182, 40, 6, -2, 12, 20, 6, 2, 1]
    for z in (1, 3, 5):
        total = 0
        for j, c in enumerate(coeffs, 1):
            t = 2*j-1
            if t >= z:
                total += c*(z*comb(t, (t-z)//2)//t)
            assert total >= 0
            if z == 5 and j == 5:
                assert total == 30
    print("prefix-test coefficients", *coeffs)


def verify(m, s, cat, choices):
    """Test the activated contribution alone, before using any other gains."""
    r = m-s+1
    price, sentinel = cut_rows(m, s, cat)
    tested = 0
    low = (1 << (s-1))-1
    for right in choices:
        by_left = [0]*(1 << s)
        for v in right:
            for u in range(low+1):
                word = (v << (s-1)) | u
                by_left[word % (1 << s)] += price[word]
        for left in sides(s, False):
            value = sentinel+sum(by_left[i] for i in left)
            # Each cut's signed slack is between -N^2 and N^2.
            # Adding the sentinel prevents carries or borrows between cuts.
            assert value & sentinel == sentinel
            tested += 1
    return tested, tested*(m+1)**2


def scalar_checks(n):
    """Check the four extreme (unactivated, activated) pairs on side R."""
    from fractions import Fraction as F
    grid = [F(i, n) for i in range(n+1)]
    tests = 0
    for A in grid:
        for p in grid:
            for q in grid:
                P = p+q-p*q
                for b, z in ((F(1, 2), F(1, 2)), (F(1, 2), 1), (1, F(1, 2)), (1, 1)):
                    B = (1-q)*b+q*z
                    upper = A*B+min(A, 1-A)*(1-B)
                    assert p*(1-q)*b+q*A >= P*upper
                    tests += 1
    return tests


if __name__ == "__main__":
    total = rows = extra = extra_rows = 0
    for m in range(1, 10):
        cat = catalogue(m)
        for s in range(max(1, m-4), min(5, m)+1):
            n, k = verify(m, s, cat, sides(m-s+1, True))
            total += n
            rows += k
            if s <= 4:
                n, k = verify(m, s, cat, extra_sides(m-s+1))
                extra += n
                extra_rows += k
    print("products", total, "ordered deterministic cuts", rows)
    print("non-self-dual right side", extra, "ordered deterministic cuts", extra_rows)
    print("qualifying additional right rules", *(len(extra_sides(j))
                                                 for j in range(1, 6)))
    n = k = 0
    for s in range(1, 5):
        a, b = verify(s+6, s, catalogue(s+6), [three_three()])
        n += a
        k += b
    print("seven-bit right example", n, "ordered deterministic cuts", k)
    prefix_test()
    print("rational scalar checks", scalar_checks(25))
    print("PASS")
