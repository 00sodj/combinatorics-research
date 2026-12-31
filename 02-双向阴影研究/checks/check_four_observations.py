"""Exact arithmetic for four-observations.tex. No external modules or data files.

The end transfer retains the final height and three Boolean properties at each
end, and sums over compatible middle paths. Pure rows with b=d=2 are also
counted by separate formulas. The checks for 110 <= m < 1600 use a recurrence
for a central hypergeometric tail, evaluated entirely with integers.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb


def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0


@lru_cache(None)
def side(b, k):
    """Read 2b-1 steps from an outer height 2k toward the middle."""
    data = Counter()
    for steps in product((-1, 1), repeat=2*b-1):
        height = 2*k
        signs = []
        for j, step in enumerate(steps, start=1):
            height += step
            if j % 2:
                signs.append(height > 0)
        data[height, any(signs), all(signs), signs[0]] += 1
    return tuple(data.items())


def accepted(m, b, d, k, l):
    length = 2*m-2*(b+d-1)
    assert length >= 0
    total = 0
    for (u, left_hit, left_all, tie), a in side(b, k):
        for (v, right_hit, right_all, _), z in side(d, l):
            if left_hit and right_hit and (tie or left_all or right_all):
                total += a*z*C(length, (length+v-u)//2)
    return total


def block(m, k, s):
    """Count the members of the lower shadow at position s."""
    return C(2*m, m-k)-sum(C(2*s-1, j)*C(2*m-2*s+1, m-k-j)
                            for j in range(max(0, s-k)))


def tail(m, k, s):
    """The same lower-shadow loss, summing from the top of its range."""
    t = 2*s-1
    x = s-k-1
    if x < 0:
        return 0
    term = C(t, x)*C(2*m-t, m-k-x)
    total = term
    while x:
        y = m-k-x
        term = term*x*(2*m-t-y)//((t-x+1)*(y+1))
        total += term
        x -= 1
    return total


def theta(m):
    denominator = 4*(2*m-1)*(2*m-3)*(2*m-5)
    return denominator-(m-3)*(m-1)*(9*m-20), denominator


def hit(m, k):
    denominator = 2*m*(2*m-1)*(2*m-2)
    return denominator-(m-k)*((2*m-1)*(2*m-2)-(m+k)*(m+k-1)), denominator


def small_ranks():
    for m in range(4, 110):
        S = C(2*m, m)
        A = accepted(m, 2, 2, 0, 0)
        p, q = theta(m)
        assert 2*A*q == S*p
        s = (m+1)//2
        for k in range(1, m+1):
            T = C(2*m, m-k)
            u, v = hit(m, k)
            for i, j, point in [(k, 0, s), (0, k, m+1-s)]:
                P = accepted(m, 2, 2, i, j)
                extra = C(2*m-6, m-4) if j == 1 else 0
                assert v*(P+extra) == T*u
                H = block(m, k, point)
                assert H == T-tail(m, k, point)
                assert S*P >= 2*A*H
        # When both ends are raised, x_1=x_m=1 implies acceptance.
    print("PASS  m=4..109, the middle singleton works on every row")


def intermediate_ranks():
    for m in range(110, 1600):
        k = (2*m+14)//15
        d, e = theta(m)
        p, q = hit(m, k)
        total = C(2*m, m-k)
        H = total-tail(m, k, (m+1)//2)
        assert d*q*H > p*e*total
    print("PASS  m=110..1599, two pure rows exclude all singleton positions")


def examples():
    cases = [
        (110, 2, 2, 55, 15, 15),
        (87, 2, 3, 27, 9, 18),
        (70, 3, 3, 35, 11, 11),
        (69, 3, 4, 27, 10, 14),
        (64, 4, 4, 32, 11, 11)]
    for m, b, d, s, k, l in cases:
        S = C(2*m, m)
        A = accepted(m, b, d, 0, 0)
        assert 0 < 2*A < S
        gaps = []
        for i, j, point in [(k, 0, s), (0, l, m-s)]:
            gap = 2*A*block(m, i+j, point)-S*accepted(m, b, d, i, j)
            assert gap > 0
            gaps.append(gap)
        for i, j in product(range(m+1), repeat=2):
            count = accepted(m, b, d, i, j)
            total = C(2*m, m-i+j)
            # Membership in the first and last block on every lifted word.
            left = total if i else C(2*m-1, m+j-1)
            right = total if j else C(2*m-1, m-i)
            if i and j:
                assert count == total
            margin = S*count-A*(left+right)
            assert margin > 0 if i+j else margin == 0
        print(f"PASS  m={m}, b={b}, d={d}, all {(m+1)**2} rows")
        print(f"  base count {A}")
        print(f"  two strict gaps {gaps[0]} and {gaps[1]}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    small_ranks()
    intermediate_ranks()
    examples()
