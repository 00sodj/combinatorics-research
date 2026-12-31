"""Independent checks of the gate, Walsh compression and biased-cube results.

Run python -I -B -S check_audit.py [optional path to gate-duals.json.gz].
Only the compressed multipliers are read, not the other checking programs.
"""
from collections import defaultdict, deque
from fractions import Fraction
from functools import lru_cache
from gzip import open as gzopen
from json import load
from math import comb, isqrt
from pathlib import Path
from sys import argv

if not __debug__:
    raise SystemExit("Please leave assertions enabled.")


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


@lru_cache(100000)
def unrestricted(t, diff):
    """Number of t-step bridges with specified height change."""
    if (t+diff) % 2:
        return 0
    return choose(t, (t+diff)//2)


def volume(m, k=0, l=0):
    return unrestricted(2*m, 2*(l-k))


@lru_cache(20000)
def constrained(m, k, l, negative, positive=0):
    """Jump between marked times directly, with signed height states."""
    t0, hist = 0, {2*k: 1}
    marks = sorted(negative+((positive,) if positive else ()))
    for j in marks:
        t = 2*j-1
        lo = max(2*k-t, 2*l-(2*m-t))
        hi = min(2*k+t, 2*l+(2*m-t))
        if j == positive:
            lo = max(lo, 1)
        else:
            hi = min(hi, -1)
        hist = {z: sum(ct*unrestricted(t-t0, z-y) for y, ct in hist.items())
                for z in range(lo, hi+1, 2)}
        t0 = t
    return sum(ct*unrestricted(2*m-t0, 2*l-y) for y, ct in hist.items())


def exact_bound(m, edges):
    """Combine both orientations, without choosing canonical representatives."""
    def flip(v):
        return tuple(m+1-x for x in reversed(v))

    signed = defaultdict(lambda: [Fraction(0)]*m)
    gate_pay = Fraction(0)
    budget = 0
    for U, i, depth, sign in edges:
        u = tuple(U)
        t = tuple(sorted(u+(i,)))
        assert tuple(sorted(set(U))) == u and i not in U
        assert all(1 <= x <= m for x in t)
        c = [Fraction(0)]*m
        for k, l, z in depth:
            assert 0 <= k <= m and 0 <= l <= m
            assert (m < 31 or k*l == 0) and type(z) is int and z > 0
            rate = Fraction(z, volume(m, k, l))
            # Count the positive mark with and without all U being negative.
            gate_pay += rate*(constrained(m, k, l, (), i) -
                              constrained(m, k, l, u, i))
            budget += z
            for pos in range(1, m+1):
                c[pos-1] += rate*constrained(m, k, l, (), pos)
        for j, y in sign:
            assert 1 <= j <= m and type(y) is int and y > 0
            c[j-1] -= y
        for j, val in enumerate(c):
            signed[t][j] += val
            signed[u][j] -= val
    contribution = Fraction(0)
    for v in set(signed).union(map(flip, list(signed))):
        mass = len(v)-2+Fraction(2*constrained(m, 0, 0, v), volume(m))
        assert mass >= 0
        u = flip(v)
        price = min(a+b for a, b in zip(signed[v], reversed(signed[u])))
        contribution += mass*price/2
    assert budget > 0
    return (contribution-gate_pay)/budget


def four_marks(m):
    k = (isqrt(m)+1)//2
    marks = (1, 2, 3, 10)
    p = Fraction(constrained(m, 0, 0, marks), volume(m))
    both = marks+tuple(m+1-t for t in reversed(marks))
    q = Fraction(constrained(m, 0, 0, both), volume(m))
    # The crossing increment uses two independent segments and two orientations.
    b = [unrestricted(2*m-1, 2*k-1)]
    for j in range(1, m):
        t = 2*m-2*j-1
        diff = unrestricted(t, 2*k-1)-unrestricted(t, 2*k+1)
        b.append(b[-1]+unrestricted(2*j-1, -1)*diff)
    assert b[-1] == volume(m, 0, k)
    a = min(b)
    c = min(s+t-2*a for s, t in zip(b, reversed(b)))
    lower = c*(1-2*p+q)-2*a*(p-q)-sum(b[j-1]-a for j in marks)
    return lower/(4*volume(m, 0, k))


def gate_checks(filename):
    with gzopen(filename, "rt", encoding="utf8") as handle:
        records = load(handle)
    assert [m for m, _ in records] == list(range(24, 89))
    values = {m: exact_bound(m, edges) for m, edges in records}
    values.update((m, four_marks(m)) for m in range(89, 625))
    for lo, hi, digits in ((24, 30, 2110109), (31, 88, 2035125),
                           (89, 624, 5711289)):
        val, idx = min((values[m], m) for m in range(lo, hi+1))
        assert idx == lo and val > Fraction(1, 5000)
        assert val*10**10//1 == digits
        print("gate ranks", lo, hi, "min at", idx, "floor x 1e10", digits)


def compression_checks():
    n = 4
    N = 1 << n
    ups = []
    for z in range(1 << N):
        if all((z >> (x | (1 << j))) & 1
               for x in range(N) if (z >> x) & 1 for j in range(n)):
            ups.append({x for x in range(N) if (z >> x) & 1})
    assert len(ups) == 168
    downs = [set(range(N))-a for a in ups]
    inner = [[sum((x ^ t) in d for x in d) for t in range(N)] for d in downs]
    count = equality = 0
    for a in ups:
        # Build the compression entries directly from Walsh characters.
        columns = [[1 if (x & j).bit_count() % 2 == 0 else -1
                    for j in range(N)] for x in a]
        vals = [sum(row[j] for row in columns) for j in range(N)]
        for flip in range(N):
            overlap = sum((x ^ flip) in a for x in a)
            diff = [2*v if (j & flip).bit_count() % 2 else 0
                    for j, v in enumerate(vals)]
            assert sum(t*t for t in diff) == 2*N*(len(a)-overlap)
            for d, data in zip(downs, inner):
                norm = sum(t*t*k for t, k in zip(diff, data))
                lhs = norm+2*N*overlap*len(d)
                target = 2*N*N*len(a & d)
                assert lhs >= target
                count += 1
                equality += lhs == target
    print("Walsh compression triples", count, "equalities", equality)


def upward_flow(supply):
    """Route integer supplies along upward cover relations by augmenting paths."""
    size = len(supply)
    n = size.bit_length()-1
    assert size == 1 << n and sum(supply) == 0
    source, sink = size, size+1
    resid = [dict() for _ in range(size+2)]
    total = sum(x for x in supply if x > 0)

    def edge(i, j, cap):
        resid[i][j] = cap
        resid[j][i] = 0

    for i, val in enumerate(supply):
        if val > 0:
            edge(source, i, val)
        elif val < 0:
            edge(i, sink, -val)
        for j in range(n):
            if not i >> j & 1:
                edge(i, i+(1 << j), total)
    routed = 0
    while routed < total:
        prev = {source: None}
        queue = deque([source])
        while queue and sink not in prev:
            i = queue.popleft()
            for j, ct in resid[i].items():
                if ct > 0 and j not in prev:
                    prev[j] = i
                    queue.append(j)
        if sink not in prev:
            return False
        step = total
        v = sink
        while v != source:
            step = min(step, resid[prev[v]][v])
            v = prev[v]
        routed += step
        v = sink
        while v != source:
            resid[prev[v]][v] -= step
            resid[v][prev[v]] += step
            v = prev[v]
    # Independently check conservation of the resulting flow.
    net = [0]*size
    for i in range(size):
        for j, ct in resid[i].items():
            if i < j < size:
                flow = total-ct
                assert flow >= 0
                net[i] += flow
                net[j] -= flow
    assert net == supply
    return True


def eight_bits(values, weights):
    """The supplied fair-bit weights have units 1/(6*64)."""
    assert len(values) == 256 and all(
        values[z]+values[255-z] == 1 for z in range(256))
    assert all(values[z] <= values[z | (1 << i)]
               for z in range(256) for i in range(8))
    sizes = [sum(values[q:q+64]) for q in range(0, 256, 64)]
    assert sizes[0]+sizes[3] == sizes[1]+sizes[2] == 64
    assert len(weights) == 6 and sum(weights) == 6*sizes[0]
    for s, count in enumerate(sizes):
        supply = [
            6*(count-64*values[64*s+x]) +
            sum(w*(1 if x >> j & 1 else -1) for j, w in enumerate(weights))
            for x in range(64)]
        assert upward_flow(supply)
    tests = 0
    for a, b, c, d in [(1, 7, 4, 5), (2, 3, 5, 7), (5, 6, 3, 11),
                        (1, 100, 99, 100), (1, 2, 1, 2)]:
        # Full 256-vertex supply, clearing the common law and allocation factors.
        supply = []
        for x in range(256):
            X, Y = x >> 6 & 1, x >> 7 & 1
            law = (a if X else b-a)*(c if Y else d-c)
            score = 2*sum(w for j, w in enumerate(weights) if x >> j & 1)
            score += 6*((sizes[1]-sizes[0])*X+(sizes[2]-sizes[0])*Y)
            supply.append(law*(score-384*values[x]))
        assert upward_flow(supply)
        tests += 1
    return tests


def biased_checks():
    tests = 0
    for lo, high in [(4, 4), (3, 4), (3, 5), (4, 5), (2, 6), (5, 6)]:
        # A lower slice threshold high, B threshold lo, then both dual slices.
        y = [int(x.bit_count() >= threshold)
             for threshold in (high, lo, 7-lo, 7-high) for x in range(64)]
        tests += eight_bits(y, [sum(y[:64])]*6)
    # A non-symmetric central orientation; ties are decided by the first sign.
    y = [int(x.bit_count() >= 4) for x in range(64)]
    y += [int(x.bit_count() >= 4 or (x.bit_count() == 3 and x & 1))
          for _ in range(2) for x in range(64)]
    y += [int(x.bit_count() >= 3) for x in range(64)]
    tests += eight_bits(y, [22]*6)
    print("8-bit all-upset flows", tests)


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    options = [root/"gate-duals.json.gz",
               root.parent/"linearbarrier"/"gate-duals.json.gz"]
    file = Path(argv[1]) if len(argv) > 1 else next(p for p in options if p.exists())
    gate_checks(file)
    compression_checks()
    biased_checks()
    print("PASS")
