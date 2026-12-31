"""Exact finite cross-checks for Sections 3--5 of five-marks.tex.

Standard-library Python 3.10+. The signed argument of Sections 6--7
is not replaced by these checks. No random choices or floating point.
"""

from collections import Counter
from itertools import permutations, product


def monotone_cube(n):
    if n == 0:
        return [0, 1]
    small = monotone_cube(n-1)
    return [u | (v << (1 << (n-1))) for u in small for v in small if u & ~v == 0]


def accepted(table, s):
    return bool((table >> s) & 1)


def monotone_intersecting(table, n):
    full = (1 << n) - 1
    for s in range(full+1):
        if accepted(table, s):
            if accepted(table, full ^ s):
                return False
            if any(not accepted(table, s | (1 << i)) for i in range(n)):
                return False
    return True


def classify(table, n):
    full = (1 << n) - 1
    family = [s for s in range(full+1) if accepted(table, s)]
    if not family:
        return 'empty'
    if any(all(s & (1 << i) for s in family) for i in range(n)):
        return 'one common bit'
    if any(s.bit_count() == 2 for s in family):
        return 'accepted pair'
    assert all(s.bit_count() >= 3 for s in family)
    if n <= 4 or all(s.bit_count() >= 4 for s in family):
        assert n >= 4 and all((s & 7).bit_count() >= 2 for s in family)
        return 'three-bit threshold'
    assert n == 5
    edges = {full ^ s for s in family if s.bit_count() == 3}
    for edge in edges:
        if sum(not (edge & q) for q in edges) <= 1:
            kept = full ^ edge
            assert kept in family
            singles = {s & kept for s in family if (s & kept).bit_count() == 1}
            assert len(singles) <= 1
            return 'one projected singleton'
    for i in range(5):
        t = 1 << i
        if sum(bool(edge & t) for edge in edges) >= 3:
            kept = full ^ t
            assert kept in family
            assert sum(accepted(table, kept ^ (1 << j))
                       for j in range(5) if j != i) >= 3
            return 'one exceptional triple'
    assert len(edges) == 5
    for t, a, b, c, d in permutations((1, 2, 4, 8, 16)):
        if {t | c, c | d, d | a, a | b, b | t} != edges:
            continue
        for u in range(16):
            s = sum(z for j, z in enumerate((a, b, c, d)) if u & (1 << j))
            entry = (int(accepted(table, s)), int(accepted(table, s | t)))
            expected = ((0, 1) if u in (3, 6, 12, 7, 14) else
                        (1, 1) if u in (11, 13, 15) else (0, 0))
            assert entry == expected
        return 'five-cycle'
    raise AssertionError('unclassified graph')


def pad(event, size, population):
    assert len(event) <= size <= len(population)
    return event | set(sorted(population - event)[:size-len(event)])


def check_grid(n, good):
    count = residual = points = 0
    for alpha, beta, gamma in product(range(n+1), repeat=3):
        if alpha + gamma > n:
            continue
        for d, e in product(range(max(alpha, beta), n+1),
                            range(max(beta, gamma), n+1)):
            count += 1
            theta = max(0, alpha + beta + gamma - d - e)
            residual += (theta > 0)
            m = n - 2*theta
            a, b, c, s, t = [v-theta for v in (alpha, beta, gamma, d, e)]
            assert 0 <= min(a, b, c) and max(s, t) <= m
            assert a+c <= m and a+b+c <= s+t
            population = set(range(m))
            A, C = set(range(a)), set(range(m-c, m))
            assert not A & C
            B = pad(set(range(max(0, a+b-s))) |
                    set(range(m-max(0, b+c-t), m)), b, population)
            D, E = pad(A | B, s, population), pad(B | C, t, population)
            masks = {3:A, 6:B, 12:C, 7:D, 14:E, 11:population,
                     13:population, 15:population}
            sums = [0]*16
            for point in range(m):
                v = sum(1 << u for u, mask in masks.items() if point in mask)
                assert v in good
                points += 1
                for u in masks:
                    sums[u] += accepted(v, u)
            for u, target in zip(masks, (alpha, beta, gamma, d, e, n, n, n)):
                assert sums[u] + theta*(1 if u in (3,6,12,7,14) else 2) == target
    return count, residual, points


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    for n in range(1, 6):
        all_tables = monotone_cube(n)
        good = [v for v in all_tables if monotone_intersecting(v, n)]
        kinds = Counter(classify(v, n) for v in good)
        print(f'{n} bits: {len(all_tables)} monotone tables, {len(good)} intersecting')
        print('  ', sorted(kinds.items()))
        if n == 4:
            four = set(good)
        if n == 5:
            assert kinds['five-cycle'] == 12
    totals = [0, 0, 0]
    for n in range(1, 13):
        totals = [a+b for a, b in zip(totals, check_grid(n, four))]
    print('Grids with denominators 1 through 12')
    print('  Feasible parameter tuples, counted per grid:', totals[0])
    print('  Tuples requiring a positive h coefficient:', totals[1])
    print('  Four-bit residual rules checked:', totals[2])
    print('PASS: classification and fractional projection decomposition.')


if __name__ == '__main__':
    main()
