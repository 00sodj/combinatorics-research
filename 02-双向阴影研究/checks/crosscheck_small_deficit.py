"""Direct walk checks for the run formulas used in check_small_deficit.py.

This small independent test enumerates bridges, up to size eight. It also
compares the deletion test with a direct sort of all nonconstant pairs.
The finite proof for the full parameter range is check_small_deficit.py.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations

import check_small_deficit as cert


def verify(ok, *detail):
    if not ok:
        raise AssertionError(detail)


def direct_bridges(r):
    by_h = [Counter() for h in range(r + 1)]
    for plus in combinations(range(2 * r), r):
        ups = set(plus)
        x = z = last = 0
        for i in range(2 * r):
            z += 1 if i in ups else -1
            if i % 2 == 0 and z > 0:
                x |= 1 << (i // 2)
            if z == 0 and i + 1 < 2 * r:
                last = (i + 1) // 2
        verify(z == 0)
        by_h[r - last][x] += 1
    for h in range(r - 1, 0, -1):
        by_h[h].update(by_h[h + 1])
    return by_h


def check_downsets(raw):
    # For n <= 4 enumerate every collection and filter for downsets.
    tested = 0
    for n in range(1, 5):
        for code in range(1 << (1 << n)):
            seen = {x for x in raw[n] if code >> x & 1}
            if any((x ^ (1 << i)) not in seen for x in seen
                   for i in range(n) if x >> i & 1):
                continue
            mass = sum(raw[n][x] for x in seen)
            verify(mass <= sum(raw[n].values()) * cert.bound(n, len(seen)), n, seen)
            tested += 1
    print("Downsets", tested)


def direct_comparison(h, r, n, u, counts, source_total, raw):
    size = (1 << n) - 1
    target_total = sum(raw.values())
    # Find the exact list of nonconstant pair coefficients for each test.
    tests = ((1, 2, 1), (2, 5, 2), (1, 3, 4), (2, 9, 8), (1, 6, 32))
    for a, b, limit in tests:
        terms = [2 * a * counts[x] * target_total - b * raw[x] * source_total
                 for x in range(1, size // 2 + 1)]
        costs = sorted((min(0, x) for x in terms))
        direct = sum(terms) - sum(costs[:limit - 1]) <= 0
        by_runs = cert.compare(n, u, r - u - n, Fraction(a, b), limit, h)
        verify(direct == by_runs, r, h, n, u, a, b, limit)


def main():
    raw = {}
    tested = patterns = 0
    for r in range(1, 9):
        by_h = direct_bridges(r)
        raw[r] = by_h[1]
        for x, count in raw[r].items():
            verify(count == cert.multiplicity(r, x), r, x)
        for bit in (0, 1):
            for allowed in range(r + 1):
                direct = Counter(count for x, count in raw[r].items()
                                 if x & 1 == bit and x.bit_count() <= allowed)
                verify(direct == dict(cert.top(r, allowed, bit)), r, bit, allowed)
        for h in range(1, r + 1):
            source = by_h[h]
            total = sum(source.values())
            verify(total == cert.N(r, h), r, h)
            for n in range(1, r + 1):
                mask = (1 << n) - 1
                for u in range(r - n + 1):
                    d = r - n - u
                    counts = Counter()
                    for x, count in source.items():
                        counts[(x >> u) & mask] += count
                    verify(counts[0] == counts[mask])
                    for x in range(1 << n):
                        verify(counts[x] * raw[n][0] <= counts[0] * raw[n][x],
                               "interval density", r, h, n, u, x)
                        if x in (0, mask):
                            continue
                        a = b = 1
                        while ((x >> a) ^ x) & 1 == 0:
                            a += 1
                        while ((x >> (n - b - 1)) ^ (x >> (n - 1))) & 1 == 0:
                            b += 1
                        lhs = counts[x] * raw[a][0] * raw[b][0]
                        rhs = cert.F(a, u, 1) * cert.F(b, d, h) * raw[n][x]
                        verify(lhs == rhs, "run formula", r, h, n, u, x, a, b)
                        patterns += 1
                    direct_comparison(h, r, n, u, counts, total, raw[n])
                    tested += 1
    print("Projected laws", tested, "nonconstant masks", patterns)
    print("Direct comparisons", tested * 5)
    check_downsets(raw)
    print("PASS")


if __name__ == "__main__":
    main()
