"""Exact spot checks for fixed-spacing.tex. Standard Python 3.10+, no -O.

The examples deliberately include spacings much closer than the final
theorem permits, as well as two pairs in the actual theorem range.
All comparisons are by cross multiplication of integers.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb, isqrt
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


@lru_cache(maxsize=8192)
def walks(t, z):
    return 0 if abs(z) > t or (t+z) % 2 else comb(t, (t+z)//2)


def eta2(n, marks):
    return max(Q(s*(n-t), t*(n-s)) for s, t in zip(marks, marks[1:]))


@lru_cache(maxsize=4096)
def words(n, marks):
    """Count complete words by conditioning on the marked heights."""
    table = {0: [1]}
    last = 0
    for index, t in enumerate(marks):
        bound, width = min(t, n-t), 1 << index
        after = {}
        for z in range(-bound, bound+1, 2):
            row = [0]*(2*width)
            offset = width if z > 0 else 0
            for x, source in table.items():
                count = walks(t-last, z-x)
                if count:
                    for j, value in enumerate(source):
                        if value:
                            row[j+offset] += count*value
            after[z] = row
        last, table = t, after
    result = tuple(sum(row[j]*walks(n-last, z) for z, row in table.items())
                   for j in range(1 << len(marks)))
    assert min(result) > 0 and sum(result) == walks(n, 0)
    assert result == result[::-1]
    return result


counts = Counter()
maxima = defaultdict(Q)


def relative(label, actual, target, squared_eta, constant):
    """Require |actual / target - 1| <= constant * eta."""
    assert target > 0
    a = (actual-target)**2 * squared_eta.denominator
    b = target**2 * squared_eta.numerator
    assert a <= constant**2*b, (label, Q(actual, target), squared_eta, constant)
    current = maxima[label]
    if a*current.denominator > b*current.numerator:
        maxima[label] = Q(a, b)
    counts[label] += 1


def mark_checks(n, marks):
    eta = eta2(n, marks)
    assert eta <= Q(1, 64), (n, marks, eta)
    low, D = words(n, marks), walks(n, 0)
    counts["mark lists"] += 1
    for k in range(1, len(marks)):
        mask = (1 << k)-1
        left, right = Counter(), Counter()
        for w, value in enumerate(low):
            left[w & mask] += value
            right[w >> k] += value
        c = 2 if min(k, len(marks)-k) == 1 else 4
        for w, value in enumerate(low):
            relative("split", value*D, left[w & mask]*right[w >> k], eta, c)
    for u, v in product(range(0, marks[0], 2), range(0, n-marks[-1], 2)):
        sides = int(u > 0)+int(v > 0)
        if not sides:
            continue
        shorter = n-u-v
        inside = tuple(s-u for s in marks)
        moved = words(shorter, inside)
        for base, mass in zip(low, moved):
            relative("one end" if sides == 1 else "both ends",
                     mass*D, base*walks(shorter, 0), eta, 10*sides)


def test_positions():
    # Every pair with rho <= 1/8 through length 72.
    for n in range(4, 73, 2):
        for marks in combinations(range(1, n, 2), 2):
            if eta2(n, marks) <= Q(1, 64):
                mark_checks(n, marks)
    # Very small rho, then three and four marks with room at either end.
    for n, marks in ((128, (3, 107)), (200, (9, 177)),
                     (2048, (3, 2045)), (32768, (3, 32765)),
                     (200, (3, 99, 197)), (260, (3, 113, 257)),
                     (420, (5, 201, 415)), (640, (7, 301, 633)),
                     (800, (1, 85, 715, 799)), (4416, (1, 67, 2207, 4349, 4415)),
                     (1600, (3, 175, 1425, 1597))):
        mark_checks(n, marks)


def show():
    for label, number in counts.items():
        if label not in maxima:
            print(label, number)
            continue
        ratio = maxima[label]
        # Round the observed maximum up to a multiple of 1/100.
        bound = 1+isqrt(max(0, 10000*ratio.numerator-1)//ratio.denominator)
        print(label, number, "maximum discrepancy / eta <=", Q(bound, 100))

@lru_cache(None)
def increasing(r):
    """Every increasing indicator, including both constants."""
    if not r:
        return [(0,), (1,)]
    return [a+b for a in increasing(r-1) for b in increasing(r-1)
            if all(x <= y for x, y in zip(a, b))]


def discard_test(table, n, marks, eta):
    """Layer cake reduces (11) to all increasing indicators vanishing at zero."""
    assert sum(table.values()) == walks(n, 0)
    assert all(a | t == t and mass >= 0 for (t, a), mass in table.items())
    counts["cut pairs"] += 1
    for f in increasing(len(marks)):
        if f[0]:
            continue
        lhs = sum(mass*f[a] for (t, a), mass in table.items())
        rhs = sum(mass*f[t] for (t, a), mass in table.items())
        if not rhs:
            assert not lhs
        else:
            relative("discard ratio", rhs+lhs, rhs, eta, 100)
        counts["all discard tests"] += 1


def product_law(*factors):
    """Independent groups, in order from low bits to high bits."""
    result = (1,)
    for row in factors:
        if len(row) > 1:
            result = tuple(x*y for y in row for x in result)
    return result


def all_exposures(n, marks):
    """Enumerate distinct exposed-block endpoints once for all cuts."""
    m, full = n//2, (1 << len(marks))-1
    eta, D = eta2(n, marks), walks(n, 0)
    assert eta <= Q(1, 64)
    prefix = [sum(1 << i for i,s in enumerate(marks) if s < 2*t)
              for t in range(m+1)]
    excursion = [1]+[2*comb(2*g-2, g-1)//g for g in range(1, m+1)]
    diff = [[Counter() for j in range(m+3)] for a in range(m+2)]

    @lru_cache(None)
    def piece(u, v):
        times = tuple(s-2*u for s in marks if 2*u < s < 2*v)
        return words(2*(v-u), times) if times else (1,)

    @lru_cache(None)
    def marginal(a):
        return words(n, tuple(s for i, s in enumerate(marks) if not a >> i & 1))

    def expose(u, v, w, x, same=False):
        # Left block (2u,2v), right block (2w,2x). An empty segment is
        # a sentinel for an absent cut, or the second copy of a shared block.
        left = prefix[v] ^ prefix[u]
        right = prefix[x] ^ prefix[w]
        keep_l = 1 << (left.bit_length()-1) if left else 0
        keep_r = right & -right
        A = (left ^ keep_l) | (right ^ keep_r)
        T = full ^ prefix[w] ^ prefix[v]
        mass = (walks(2*u, 0)*excursion[v-u]*walks(2*(w-v), 0)
                *excursion[x-w]*walks(2*(m-x), 0))
        old = product_law(piece(0, u), (1, 1) if left else (1,),
                          piece(v, w), (1, 1) if right else (1,), piece(x, m))
        base = marginal(A)
        assert len(old) == len(base)
        total = sum(old)
        for a, b in zip(old, base):
            relative("retained density", a*D, b*total, eta, 150)
        counts["exposures"] += 1
        # Add the path mass at all cut locations lying in these blocks.
        a0, a1 = (u+1, v) if v > u else (0, 0)
        j0, j1 = (w+1, x) if x > w else (m+1, m+1)
        if same:
            j0, j1 = a0, a1
        for a, sign1 in ((a0, 1), (a1+1, -1)):
            for j, sign2 in ((j0, 1), (j1+1, -1)):
                diff[a][j][T, A] += sign1*sign2*mass

    blocks = list(combinations(range(m+1), 2))
    for u, v in [(0, 0)]+blocks:
        if v-u >= 2:
            expose(u, v, v, v, True)
        expose(u, v, m, m)
        for w, x in combinations(range(v, m+1), 2):
            expose(u, v, w, x)

    for a in range(m+1):
        for j in range(m+2):
            # Invert the two-dimensional difference array.
            table = diff[a][j]
            if a:
                table.update(diff[a-1][j])
            if j:
                table.update(diff[a][j-1])
            if a and j:
                table.subtract(diff[a-1][j-1])
            if a < j:
                discard_test(+table, n, marks, eta)
                assert all(v >= 0 for v in table.values())
                if a in (0, 1, m//2, m) and j in (2, m//2+1, m, m+1):
                    assert +table == cut_law(n, marks, 2*a-1, 2*j-1)


def cut_law(n, marks, left, right):
    """Independent count by reflected transition kernels at marks and cuts.

    Positive magnitudes x,y have transfer K(y-x)+K(y+x). Staying in
    one excursion contributes K(y-x)-K(y+x), by reflection. The mask
    records which neighbouring observation times have the same block.
    """
    times = sorted(set(marks) | {x for x in (left, right) if 0 < x < n})
    start = times[0]
    state = {z: [2*walks(start, z)] for z in range(1, min(start, n-start)+1, 2)}
    for k, (s, t) in enumerate(zip(times, times[1:])):
        after = {}
        for y in range(1, min(t, n-t)+1, 2):
            row = [0] * (2 << k)
            for x, source in state.items():
                reflected = walks(t-s, y+x)
                same = walks(t-s, y-x)-reflected
                assert same >= 0
                for mask, value in enumerate(source):
                    row[mask] += 2*reflected*value
                    row[mask | (1 << k)] += same*value
            after[y] = row
        state = after
    result = Counter()
    for mask in range(1 << (len(times)-1)):
        mass = sum(row[mask]*walks(n-times[-1], z) for z,row in state.items())
        if not mass:
            continue
        groups = []
        for i, t in enumerate(times):
            if not i or not mask >> (i-1) & 1:
                groups.append([])
            groups[-1].append(t)
        A, T = 0, 0
        for block in groups:
            positions = [i for i,s in enumerate(marks) if s in block]
            if min(block) <= left or max(block) >= right:
                T |= sum(1 << i for i in positions)
            if left in block:
                A |= sum(1 << i for i in positions[:-1])
            elif right in block:
                A |= sum(1 << i for i in positions[1:])
        result[T, A] += mass
    return result


def test_cuts():
    for n, marks in ((20, (3, 19)), (36, (3, 33)), (70, (1, 35, 69))):
        all_exposures(n, marks)
    n, marks = 1600, (3, 175, 1425, 1597)
    pairs = [(-1, 1601), (3, 1597), (175, 1425), (101, 1499),
             (177, 1423), (1, 1599), (-1, 1425), (175, 1601)]
    for a, j in pairs:
        table = cut_law(n, marks, a, j)
        if (a, j) == (3, 1597):
            assert table[15, 9] > 0  # one discard on each side
        discard_test(table, n, marks, eta2(n, marks))

def edge_words(n, s, u):
    """Exact joint law at s and n-u without evaluating giant binomials."""
    def falling(a, k):
        result = 1
        for i in range(k):
            result *= a-i
        return result
    table = [0]*4
    for l, r in product(range(s+1), range(u+1)):
        mask = int(2*l > s)+2*int(2*r < u)
        table[mask] += (comb(s,l)*comb(u,r)*falling(n//2,l+r)
                        *falling(n//2,s+u-l-r))
    assert sum(table) == falling(n, s+u)
    return table


def test_large():
    ref = edge_words(40, 5, 7)
    small = words(40, (5, 33))
    assert all(a*sum(small) == b*sum(ref) for a,b in zip(ref,small))
    for n, s, u in ((2**24, 5, 7), (10**12, 9, 11)):
        eta = eta2(n, (s, n-u))
        assert eta <= Q(1, 2**40)
        prior = edge_words(n,s,u)
        for a in prior:
            relative("large split", 4*a, sum(prior), eta, 2)
        for i, j in product(range(0,s,2), range(0,u,2)):
            if not i+j:
                continue
            after = edge_words(n-i-j, s-i, u-j)
            for a,b in zip(prior,after):
                relative("large shift", b*sum(prior), a*sum(after), eta,
                         10*(int(i>0)+int(j>0)))

    # Three low subbridges separated by two singleton boundary marks.
    marks = (1, 67, 2207, 4349, 4415)
    original = words(4416, marks)
    for a in original:
        relative("five groups", sum(original), 32*a, eta2(4416, marks), 150)

if __name__ == "__main__":
    test_positions()
    test_cuts()
    test_large()
    show()
    print("All exact checks passed.")
