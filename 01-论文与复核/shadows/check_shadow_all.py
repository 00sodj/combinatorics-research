"""Exact finite audits for shadow-all.tex and weighted-shadow.tex.

Run with: python check_shadow_all.py
Requires only Python 3.10+. All checks use integers. No random sampling,
optimization package or external input is involved. This file checks the
proofs on small spaces. The general arguments are in the manuscripts.
"""

from collections import Counter, defaultdict, deque
from itertools import combinations, product
from math import comb, gcd
import sys


if not __debug__:
    sys.exit("Run without -O so the checks remain active.")


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def words(n, r):
    return [sum(1 << i for i in js) for js in combinations(range(n), r)]


def value(n, R, k, j):
    """Number of accepted paths with starting height 2k for a majority."""
    return sum(choose(2*j-1, q) * choose(n-2*j+1, R-k-q)
               for q in range(max(0, j-k), 2*j))


def candidate(n, R, j):
    """Size, then *negative* lower shadow sizes. Index 0 is empty."""
    if not j:
        return (0,)*(R+1)
    return (value(n, R, 0, j),) + tuple(-value(n, R, k, j)
                                       for k in range(1, R+1))


def delta(d, k, j):
    return ((choose(2*j-1, j-k)-choose(2*j-1, j-k-1))
            * comb(2*(d-j)-1, d-j))


def suffix(n, R, d):
    m = n-2*d
    if not m:
        return 1
    num = (n-2*R)*comb(m, R-d)
    assert num % m == 0
    return num // m


def candidate_checks():
    cases = 0
    for n in range(2, 41):
        for R in range(1, n//2+1):
            for k in range(1, R+1):
                totals = [0]*(R+1)
                for d in range(1, R+1):
                    v = comb(2*d-1, d)-choose(2*d-1, d-k)
                    for j in range(d, 0, -1):
                        if j < d:
                            v -= delta(d, k, j)
                        totals[j] += suffix(n, R, d)*v
                for j in range(1, R+1):
                    direct = value(n, R, 0, j)-value(n, R, k, j)
                    assert totals[j] == direct, (n, R, k, j)
                    cases += 1
                if k == 1:
                    assert totals[R] == 0 and all(z < 0 for z in totals[1:R])
                if k >= 2:
                    assert totals[R] > 0
                if n == 2*R and k < R:
                    assert all(z < totals[R] for z in totals[1:R])
                if k == R and n > 2*R:
                    assert all(z < totals[1] for z in totals[2:])
    print("Direct counts versus last-zero sums, n <= 40:", cases)


def det(rows):
    if not rows:
        return 1
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in rows[1:]])
               for j, x in enumerate(rows[0]) if x)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def weight_rays(vals):
    """Extreme-ray tests for all nonnegative real rewards and costs.

    Each vector v has coordinates (size, -shadow_1, ..., -shadow_R).
    The allowed objective has an arbitrary nonnegative coefficient on each
    coordinate, with no constraint tying the reward to the costs. The empty
    family is included as a candidate of value zero.
    In a cone where candidate j maximizes this objective, facet equations
    are coordinate zeros or ties v_j = v_i in objective. A nonzero extreme
    ray lies on d-1 independent such equations in dimension d. Integer
    cofactors give a direction vector. Extra nonnegative directions are
    harmless. Testing all rays also detects noncandidate ties, since each
    ray in a positive combination must tie if the combination does. A
    nonempty family cannot tie a nonzero ray with zero size reward. At
    n=2R, any nonexceptional objective has a positive cost at some k<R,
    so some contributing ray must itself be nonexceptional.
    """
    d = len(vals[0])
    axes = [tuple(int(i == j) for i in range(d)) for j in range(d)]
    rays = set()
    for v in vals:
        rows = axes + [tuple(a-b for a, b in zip(v, w))
                       for w in vals if w != v]
        for mat in combinations(rows, d-1):
            z = tuple((-1)**i*det([r[:i]+r[i+1:] for r in mat])
                      for i in range(d))
            if max(z) <= 0:
                z = tuple(-x for x in z)
            if min(z) < 0 or max(z) == 0:
                continue
            g = gcd(*z)
            z = tuple(x//g for x in z)
            if all(dot(z, row) >= 0 for row in rows):
                rays.add(z)
    assert set(axes) <= rays
    return sorted(rays)


def family_checks(n, R, shifted):
    """Enumerate by direct disjointness. At n >= 8 restrict to left shifts."""
    level = sorted(words(n, R))
    index = {x: i for i, x in enumerate(level)}
    allow = [sum(1 << i for i, x in enumerate(level) if x & y)
             for y in level]
    need = []
    for y in level:
        req = 0
        if shifted:
            for j in range(n):
                if y & (1 << j):
                    for i in range(j):
                        if not y & (1 << i):
                            req |= 1 << index[y ^ (1 << j) ^ (1 << i)]
        need.append(req)
    lower = [words(n, R-k) for k in range(1, R+1)]
    shadows = [tuple(sum(1 << i for i, x in enumerate(layer) if x & y == x)
                     for layer in lower) for y in level]
    vals = [candidate(n, R, j) for j in range(R+1)]
    rays = weight_rays(vals)
    ordinary = {tuple(int(i == 0 or i == k) for i in range(R+1)): k
                for k in range(R+1)}
    tested = [(w, max(dot(w, v) for v in vals))
              for w in set(rays).union(ordinary)]
    candidates = defaultdict(set)
    for j in range(1, R+1):
        for core in words(n, 2*j-1):
            h = sum(1 << i for i, x in enumerate(level)
                    if (x & core).bit_count() >= j)
            candidates[h].add(j)

    cache = {}
    eq = [0]*(R+1)
    total = 0

    def visit(family, remaining, lowers):
        nonlocal total
        total += 1
        s = family.bit_count()
        v = (s,) + tuple(-x.bit_count() for x in lowers)
        if v not in cache:
            strict_or_candidate = False
            ordinary_ties = []
            for w, upper in tested:
                score = dot(v, w)
                assert score <= upper, (n, R, w, v, upper)
                if score == upper:
                    if not s:
                        assert upper == 0
                    elif n == 2*R and sum(w[1:R]) == 0:
                        assert w[0] and 2*s == len(level)
                    else:
                        assert w[0]
                        strict_or_candidate = True
                        if n == 2*R:
                            assert v == vals[R]
                    if w in ordinary:
                        ordinary_ties.append(ordinary[w])
            cache[v] = (strict_or_candidate, ordinary_ties)
        require, ordinary_ties = cache[v]
        if require:
            assert family in candidates, (n, R, family, v)
            if n == 2*R:
                assert R in candidates[family]
        if family in candidates:
            assert all(vals[j] == v for j in candidates[family])
        for k in ordinary_ties:
            eq[k] += 1
        while remaining:
            bit = remaining & -remaining
            remaining -= bit
            i = bit.bit_length()-1
            if family & need[i] == need[i]:
                visit(family | bit, remaining & allow[i],
                      tuple(a | b for a, b in zip(lowers, shadows[i])))

    visit(0, (1 << len(level))-1, (0,)*R)
    assert all(eq)
    print(f"  n={n:2} R={R} {'shifted' if shifted else 'all    '} "
          f"families={total:8} profiles={len(cache):5} rays={len(rays):3} "
          f"maximizer counts [size,k=1..R]={eq}", flush=True)
    return total


def paths(n, R, k):
    """All paths from 2k to 2R-n, independent of the family enumeration."""
    if k > R:
        return
    for ups in combinations(range(n), R-k):
        p = [2*k]
        for i in range(n):
            p.append(p[-1]+(1 if i in ups else -1))
        assert p[-1] == 2*R-n
        yield tuple(p)


def signset(p):
    return sum(1 << i for i, x in enumerate(p[1::2]) if x > 0)


def neg(p):
    return tuple(-x for x in p)


def functions(d):
    """Monotone intersecting functions as truth tables, including zero."""
    full = (1 << d)-1

    def grow(x, selected):
        while x:
            if (not selected >> (full ^ x) & 1 and
                    all(selected >> (x | (1 << i)) & 1
                        for i in range(d) if not x >> i & 1)):
                yield from grow(x-1, selected | (1 << x))
            x -= 1
        yield selected

    yield from grow(full, 0)


def injection_checks():
    print("Signed-bridge injections, including starting heights above 2d:")
    branches = [0, 0, 0]
    strict = 0
    for d in range(1, 6):
        base = {p: signset(p) for p in paths(2*d, d, 0)}
        high = [None] + [{q: signset(q) for q in paths(2*d, d, k)}
                         for k in range(1, d+2)]
        total = 0
        for table in functions(d):
            total += 1
            if table == 0:
                for k in range(1, d+2):
                    assert comb(2*d-1, d) >= choose(2*d-1, d-k)
                continue
            accepted = {x for x in range(1 << d) if table >> x & 1}
            j = next(i for i in range(1, d+1) if (1 << i)-1 in accepted)
            bit = 1 << (j-1)
            u = 2*j-1
            B = {p for p, x in base.items() if not x & bit and x in accepted}
            C = {p for p, x in base.items() if x & bit and x not in accepted}
            image_b = {neg(p) for p in B}
            assert image_b <= C and len(image_b) == len(B)
            branches[0] += len(B)
            for k in range(1, d+2):
                A = {q for q, x in high[k].items() if x & bit and x not in accepted}
                D = {q for q, x in high[k].items() if not x & bit and x in accepted}
                image_c, image_d = set(image_b), set()
                for q in A:
                    tau = q.index(0)
                    assert tau < u
                    qp = q[:tau] + neg(q[tau:])
                    if high[k][qp] in accepted:
                        assert qp in D and qp not in image_d
                        assert qp.index(0) == tau
                        image_d.add(qp)
                        branches[1] += 1
                    else:
                        sig = q.index(k)
                        assert sig < tau
                        p = tuple(2*k-z for z in q[:sig])+q[sig:]
                        assert p in C and p not in image_c
                        assert p.index(k) == sig
                        assert base[neg(p)] not in accepted
                        assert base[neg(p)] & ~high[k][qp] == 0
                        image_c.add(p)
                        branches[2] += 1
                assert len(image_c)+len(image_d) == len(A)+len(B)
                if j == d and bit not in accepted:
                    unused = [p for p in base if base[p] == bit]
                    assert len(unused) == comb(2*j-2, j-1)//j
                    assert set(unused) <= C-image_c
                    strict += 1
        print(f"  d={d}: {total} functions")
    print("  B to C, A to D, A to C:", branches)
    print("  Strict singleton obstructions:", strict)
    assert all(branches) and strict


def update(p, s, bit):
    """One step of the common-bit coupling of Lemma 2."""
    lo, hi = max(p[s-1], p[s+1])-1, min(p[s-1], p[s+1])+1
    if s % 2:
        positive = p[s] > 0
        if positive:
            lo = max(lo, 1)
        else:
            hi = min(hi, -1)
    else:
        positive = p[s-1] > 0 and p[s+1] > 0
    assert lo <= hi and hi-lo in (0, 2)
    x = hi if bit == positive else lo
    return p[:s]+(x,)+p[s+1:]


def ordered(p, q):
    return all(a <= b for a, b in zip(p, q))


def local_updates():
    tests = 0
    for parity in (0, 1):
        triples = [(h+a, h, h+b) for h in range(-12, 13)
                   for a in (-1, 1) for b in (-1, 1) if h % 2 == parity]
        for bit in (0, 1):
            results = {}
            for p in triples:
                start = 1 if parity == 0 else 0
                pad = (0,)*start
                q = update(pad+p, start+1, bit)[start:]
                assert update(pad+neg(p), start+1, bit)[start:] == neg(q)
                results[p] = q
            for p, q in product(triples, repeat=2):
                if ordered(p, q):
                    assert ordered(results[p], results[q])
                    tests += 1
    print("Ordered local update pairs:", tests)


def coupling_checks():
    classes = states = pairs = transitions = 0
    for n in range(2, 11):
        for R in range(1, n//2+1):
            moves = list(product(range(1, n), (0, 1)))
            grouped = defaultdict(set)
            for k in range(R+1):
                for p in paths(n, R, k):
                    grouped[k, signset(p)].add(p)
            for (k, x), block in grouped.items():
                classes += 1
                states += len(block)
                graph = {p: Counter(update(p, s, b) for s, b in moves) for p in block}
                for p in block:
                    assert set(graph[p]) <= block
                    for q, m in graph[p].items():
                        assert graph[q][p] == m
                todo = [next(iter(block))]
                seen = set(todo)
                while todo:
                    p = todo.pop()
                    fresh = set(graph[p])-seen
                    seen.update(fresh)
                    todo.extend(fresh)
                assert seen == block
                if k:
                    for p, q in product(grouped[0, x], block):
                        assert tuple(map(min, p, q)) in grouped[0, x]
                        assert tuple(map(max, p, q)) in block
                        pairs += 1
            full = (1 << R)-1
            initial = tuple(tuple(0 if s % 2 == 0 else
                                  (1 if x & (1 << (s//2)) else -1)
                                  for s in range(2*R+1)) +
                            tuple(range(-1, 2*R-n-1, -1)) for x in range(full+1))
            assert all(p in grouped[0, x] for x, p in enumerate(initial))
            if n > 7:
                continue
            # Exhaust the reachable states of the entire joint chain.
            queue = deque([initial])
            seen = {initial}
            while queue:
                state = queue.popleft()
                for x, p in enumerate(state):
                    assert ordered(p, neg(state[full ^ x]))
                    for i in range(R):
                        assert ordered(p, state[x | (1 << i)])
                for s, b in moves:
                    nxt = tuple(update(p, s, b) for p in state)
                    transitions += 1
                    if nxt not in seen:
                        queue.append(nxt)
                        seen.add(nxt)
    print("Conditional path classes, paths, ordered initializations:",
          classes, states, pairs)
    print("Reachable full simultaneous-chain transitions, n <= 7:", transitions)


if __name__ == "__main__":
    candidate_checks()
    local_updates()
    coupling_checks()
    injection_checks()
    print("Direct family enumeration and all nonnegative weight cones:")
    total = sum(family_checks(n, R, n >= 8)
                for n in range(2, 12) for R in range(1, min(4, n//2)+1))
    print("Total families:", total)
    print("All finite audits passed.")

