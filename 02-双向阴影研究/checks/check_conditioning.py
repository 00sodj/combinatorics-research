"""Exact, independent flow checks for Conditioning on an intersecting event.

Python 3.10+, standard library. These examples illustrate the theorem.
The flow tests use no polynomial identities, external files or LP package.
"""
from collections import deque
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm

if not __debug__:
    raise SystemExit("Enable Python assertions by removing -O.")


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask -= b


def odds_checks(weights):
    """Check both single-site conditions by integer cross multiplication."""
    full = len(weights) - 1
    assert full > 0 and full & (full + 1) == 0
    assert all(isinstance(w, int) and w > 0 for w in weights)
    for i in bits(full):
        for x in range(full + 1):
            if x & i:
                continue
            y = full ^ i ^ x
            assert weights[x | i] * weights[y | i] <= weights[x] * weights[y]
            for j in bits(y):
                assert weights[x | i] * weights[x | j] <= weights[x] * weights[x | i | j]


def law(weights, family):
    z = sum(weights[x] for x in family)
    return [Q(w, z) if x in family else Q(0) for x, w in enumerate(weights)]


def primitive(row):
    row = tuple(row)
    den = lcm(*(v.denominator for v in row))
    nums = [int(v * den) for v in row]
    g = gcd(*nums) or 1
    return tuple(n // g for n in nums)


def cut_or_flow(net):
    """net is supply minus demand. Only upward transfers are allowed."""
    n = len(net)
    assert sum(net) == 0
    source, sink = n, n + 1
    adj = [dict() for _ in range(n + 2)]
    need = sum(max(0, v) for v in net)
    done = 0

    def arc(u, v, c):
        adj[u][v] = c
        adj[v][u] = 0

    for x, b in enumerate(net):
        if b > 0:
            arc(source, x, b)
        if b < 0:
            arc(x, sink, -b)
        for bit in bits((n - 1) ^ x):
            arc(x, x | bit, need + 1)
    while done < need:
        prev = {source: source}
        q = deque([source])
        while q and sink not in prev:
            x = q.popleft()
            for y, cap in adj[x].items():
                if cap and y not in prev:
                    prev[y] = x
                    q.append(y)
        if sink not in prev:
            event = [x for x in prev if x < n]
            assert sum(net[x] for x in event) > 0
            assert all(x | b in prev for x in event for b in bits((n - 1) ^ x))
            return event
        path = []
        v = sink
        while v != source:
            u = prev[v]
            path.append((u, v))
            v = u
        d = min(adj[u][v] for u, v in path)
        done += d
        for u, v in path:
            adj[u][v] -= d
            adj[v][u] += d

    # Read the final integer flow directly and verify the divergences.
    for x, supply in enumerate(net):
        outflow = sum(adj[x | b][x] for b in bits((n - 1) ^ x))
        inflow = sum(adj[x][x ^ b] for b in bits(x))
        assert outflow - inflow == supply
    return None


def average(vertices):
    return tuple(Q(sum(col), len(vertices)) for col in zip(*vertices))


def restrict(vertices, direction):
    """Intersect the current polytope with direction . alpha <= 0.

    Retaining all crossing segments, including redundant ones, is harmless.
    """
    distance = {v: sum(x * y for x, y in zip(v, direction)) for v in vertices}
    keep = {v for v, d in distance.items() if d <= 0}
    for lo, hi in combinations(vertices, 2):
        a, b = distance[lo], distance[hi]
        if a * b < 0:
            keep.add(tuple((b * x - a * y) / (b - a) for x, y in zip(lo, hi)))
    assert keep, "No feasible mixture in this example."
    return keep


def solve(weights, family, r):
    full = len(weights) - 1
    odds_checks(weights)
    assert family and 0 not in family
    assert all(full ^ x not in family for x in family)
    assert all(x | j in family for x in family for j in bits(full ^ x))
    target = law(weights, family)
    vals = range(full + 1)
    coords = [law(weights, {x for x in vals if x & (1 << j)}) for j in range(r)]
    rows = [tuple(v - target[x] for v in col) for x, col in enumerate(zip(*coords))]
    vertices = {tuple(Q(i == j) for j in range(r)) for i in range(r)}
    cuts = set()
    while True:
        alpha = average(vertices)
        assert min(alpha) >= 0 and sum(alpha) == 1
        net = primitive(sum(x * y for x, y in zip(alpha, row)) for row in rows)
        event = cut_or_flow(net)
        if event is None:
            assert sum(x * y for x, y in zip(alpha, rows[full])) <= 0
            return alpha, len(cuts)
        row = primitive(tuple(sum(col) for col in zip(*(rows[x] for x in event))))
        assert row not in cuts
        cuts.add(row)
        vertices = restrict(vertices, row)


def mask(labels):
    return sum(1 << (int(c) - 1) for c in labels)


def example_rules():
    ten = {mask(t) for t in "123 124 135 245 345 236 146 346 156 256".split()}
    nine = ten - {mask("345")}
    eight = nine - {mask("245")}
    pasch = {mask(t) for t in "123 145 246 356".split()}
    top = {z for z in range(64) if z.bit_count() >= 4}
    yield "8a", top | eight
    yield "8b", (top | eight) - {63 ^ mask("16")}
    yield "9", top | nine
    yield "10", top | ten
    yield "P", (top | pasch) - {63 ^ mask(p) for p in ["34", "25", "16"]}


def ising(bias, edges):
    weights = []
    for x in range(1 << len(bias)):
        w = 1
        for j, mult in enumerate(bias):
            if not x & (1 << j):
                w *= mult
        for i, j, mult in edges:
            if (x >> i & 1) == (x >> j & 1):
                w *= mult
        weights.append(w)
    return weights

def report(tag, weights, f, r):
    alpha, cuts = solve(weights, f, r)
    print(tag, "cuts", cuts, "weights", *alpha)


def main():
    product = ising([1, 2, 3, 4, 5, 6], [])
    graph = ising([1, 1, 2, 1, 1, 1, 1, 3],
                  [(i, (i + 1) % 8, 2) for i in range(8)] + [(1, 7, 3), (4, 6, 4)])
    cases = [("fair", [1] * 64), ("biased", product), ("8-spin", graph)]
    for tag, w in cases:
        for name, f in example_rules():
            family = {x for x in range(len(w)) if (x & 63) in f}
            report(f"{tag}/{name}", w, family, 6)
    three = [7, 56, 448]
    family = {x for x in range(512) if sum((x & t).bit_count() >= 2 for t in three) >= 2}
    report("majority of three majorities", ising([2] * 9, []), family, 9)
    # Outside the allowed bias range, conditioning on majority can lose.
    p = Q(2, 3)
    prob = 3 * p**2 * (1 - p) + p**3
    assert p**3 / prob < p**2
    # Complementary conditional bias alone is insufficient.
    w = [8 >> (x.bit_count() * (x.bit_count() - 1) // 2) for x in range(8)]
    e = lambda z: sum(law(w, {x for x in range(8) if (x & z) == z})[4:])
    assert e(3) == Q(1, 5) < Q(5, 17) == e(1) == e(2) < e(4) == 1
    print("PASS: 16 exact upward flows and two three-bit obstructions.")


if __name__ == "__main__":
    main()
