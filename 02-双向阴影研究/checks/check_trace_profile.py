"""Exact finite checks for trace-profile.tex, Python 3 standard library.

The arrays are the trace counts of Theorem 2. The code generates arrays rather
than original set families. Use "python -B check_trace_profile.py" for checks
or "python -B check_trace_profile.py s r e" for one modest instance.
"""
from functools import lru_cache
from itertools import combinations
from math import comb
import sys


def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0


@lru_cache(None)
def upper(n, k, z):
    """Upper shadow of the lexicographic first z sets of size k."""
    if not z or k == n:
        return 0
    if k == 0:
        return n
    first = C(n-1, k-1)
    if z <= first:
        return upper(n-1, k-1, z)
    return C(n-1, k) + upper(n-1, k, z-first)


def verify_shadows():
    count = 0
    for n in range(1, 10):
        universe = set(range(n))
        for k in range(n):
            known = set()
            assert upper(n, k, 0) == 0
            count += 1
            for j, row in enumerate(combinations(range(n), k), 1):
                row = frozenset(row)
                known.update(row | {point} for point in universe - row)
                assert len(known) == upper(n, k, j)
                count += 1
    return count


def layer_counts(s, h):
    return tuple(C(2*s-1, s-i) for i in range(1, h+1))


def caps(s, h):
    return tuple(C(2*s-2, s-i-1) for i in range(1, h+1))


def arrays(s, h):
    cap = caps(s, h)
    def recurse(reversed_tail):
        i = h-len(reversed_tail)
        if i == 0:
            yield reversed_tail[::-1]
            return
        lo = upper(2*s-1, s-i-1, reversed_tail[-1]) if reversed_tail else 0
        for val in range(lo, cap[i-1]+1):
            yield from recurse(reversed_tail+(val,))
    return tuple(recurse(()))


def fill(cost):
    """Turn a table of costs at exact capacity into all costs for at least e."""
    for k in range(len(cost)-2, -1, -1):
        cost[k] = min(cost[k+1], cost[k])
    return [val-index for index, val in enumerate(cost)]


def first_layer(a, b, c, d, e):
    if not e:
        return 0
    return min(b*x + (a-x)*((e+x-1)//x) - e
               for x in range((e+d-1)//d, c+1))


def profiles(s, r):
    assert s >= 1 and r >= 1
    h = min(s, r)
    a, b = layer_counts(s,h), layer_counts(r,h)
    c, d = caps(s,h), caps(r,h)
    lx, ry = arrays(s,h), arrays(r,h)
    total = sum(i*j for i,j in zip(a,b))
    assert 2*total == C(2*(s+r-1), s+r-1)
    infinity = 3*total+1
    negmax = sum(i*j for i,j in zip(c,d))
    one_max = sum(i*j for i,j in zip(c,b))
    both, deep = [[infinity]*(negmax+1) for _ in range(2)]
    one = [infinity]*(one_max+1)
    for x in lx:
        yl = sum(i*j for i,j in zip(x,b))
        one[yl] = yl
        for y in ry:
            cap = sum(i*j for i,j in zip(x,y))
            price = yl + sum(i*j for i,j in zip(a,y)) - cap
            both[cap] = min(both[cap], price)
            if cap > x[0]*y[0]:
                deep[cap] = min(deep[cap], price)
    both, deep, one = map(fill, (both, deep, one))
    assert all(0 <= num <= total for num in both + one)
    # Verify every point against the exact lower polygonal line of Theorem 3.
    left_cap = left_cost = 0
    for i in range(h-1):
        width = c[i]*d[i]
        rise = a[i]*d[i]+b[i]*c[i]-2*width
        for delta in range(width+1):
            gap = width*(both[left_cap+delta]-left_cost) - delta*rise
            if delta == 0 or delta == width:
                assert gap == 0
            else:
                assert gap > 0
        left_cap += width
        left_cost += rise
    assert left_cap == negmax
    for e, deficit in enumerate(both):
        assert deficit >= 2*e
        assert (deficit+2*e)**2 >= 4*a[0]*b[0]*e
        if e <= c[0]*d[0]:
            assert deficit == first_layer(a[0],b[0],c[0],d[0],e)
            assert deep[e] > deficit
    if s >= 3 and r >= 2:
        start = (s+1)*b[0]
        stop = start+b[1]
        for e in range(stop+1):
            price = (e+b[0]-1)//b[0]*b[0] if e <= start else stop
            assert one[e] == price-e
    return both, one, len(lx)*len(ry)


def verify_large_example():
    a, b = layer_counts(9,3), layer_counts(8,3)
    c, d = caps(9,3), caps(8,3)
    assert a == (24310, 19448, 12376)
    assert b == (6435, 5005, 3003)
    assert c == (11440, 8008, 4368)
    assert d == (3003, 2002, 1001)
    x1, y1, x2, y2 = c[0]-1, d[0], c[1]-7, d[1]
    assert upper(17, 7, x2) <= x1 and upper(15, 6, y2) <= y1
    e = x1*y1+x2*y2
    t = e-c[0]*d[0]
    assert e == 50369319 and t == 16014999
    for u,v in [(a,c),(b,d)]:
        assert 2*u[1] <= 5*v[1] and 2*v[1] < u[1]
        assert 2*u[2] >= u[1] and u[2]+1 >= u[1]-v[1]
    def price(i,x,y):
        return a[i]*y+b[i]*x-x*y
    table = []
    for y in range((t+c[1]-1)//c[1], d[1]+1):
        x = (t+y-1)//y
        table.append((y,x,price(1,x,y)))
    assert table == [(2000,8008,62960040), (2001,8004,62959464),
                     (2002,8000,62958896)]
    estimate = price(0,c[0],d[0])+min(row[2] for row in table)
    example = price(0,x1,y1)+price(1,x2,y2)
    assert estimate-example == 429
    print("s=9, r=8, improvement over full first projections", estimate-example)


def main():
    if len(sys.argv) == 4:
        s, r, e = map(int, sys.argv[1:])
        if min(s,r) < 1 or e < 0:
            raise ValueError("Require s,r >= 1 and e >= 0")
        both, one, num = profiles(s,r)
        print(f"s={s}, r={r}, e={e}, array pairs={num}")
        print("two-sided minimum", both[e] if e < len(both) else "infeasible")
        print("one-sided minimum", one[e] if e < len(one) else "infeasible")
        return
    assert len(sys.argv) == 1
    verify_large_example()
    checks = verify_shadows()
    cases = [(s,r) for s in range(1,5) for r in range(1,5)] + [(5,3),(3,5)]
    pairs = totals = initial = 0
    for s,r in cases:
        both, one, num = profiles(s,r)
        pairs += num
        totals += len(both) + len(one)
        initial += 1+caps(s,1)[0]*caps(r,1)[0]
        if s == r == 4:
            print("s=r=4, e=176:", "two-sided", both[176], "one-sided", one[176])
    print("lexicographic shadow checks", checks)
    print("ordered (s,r) pairs", len(cases))
    print("admissible array pairs", pairs)
    print("one- and two-sided entries", totals)
    print("first-layer costs and strict comparisons", initial)
    print("PASS")


if __name__ == "__main__":
    main()
