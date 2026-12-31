"""Independent finite checks for 'Concave cut costs on trees'.

Run python check_cuts.py [maximum_order]. The default order is 10.
Standard library only. All arithmetic is exact. The program first groups
all unlabelled weighted trees by their prescribed degree/mass pairs. Within
each group it compares the full set of profiles against a separate recursive
Huffman construction. It tests equality cases up to weighted isomorphism.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import accumulate, combinations, combinations_with_replacement, product
import sys


def check(test, *details):
    if not test:
        raise ArithmeticError(details)


counts = Counter()


def graph(n, edges):
    rows = [[] for _ in range(n)]
    for i, j in edges:
        rows[i].append(j)
        rows[j].append(i)
    return tuple(tuple(sorted(row)) for row in rows)


def orient(A, root=0):
    p = [None] * len(A)
    p[root] = -1
    order = [root]
    for i in order:
        for j in A[i]:
            if p[j] is None:
                p[j] = i
                order.append(j)
    return p, order


def sums(p, order, w):
    s = list(w)
    for i in reversed(order[1:]):
        s[p[i]] += s[i]
    return s


def rooted_code(A, w, i, parent=-1):
    return w[i], tuple(sorted(rooted_code(A, w, j, i) for j in A[i] if j != parent))


def code(A, w):
    """Canonicalize at the ordinary centroid(s), minimizing over both if tied."""
    n = len(A)
    p, order = orient(A)
    check(len(order) == n and sum(map(len, A)) == 2*n-2, "not a tree")
    sizes = sums(p, order, [1]*n)
    return min(rooted_code(A, w, i) for i in order if 2*(n-sizes[i]) <= n
               and all(2*sizes[j] <= n for j in A[i] if j != p[i]))


def decode(root):
    edges = []
    weights = []

    def add(node, parent=-1):
        i = len(weights)
        weights.append(node[0])
        if parent >= 0:
            edges.append((parent, i))
        for child in node[1]:
            add(child, i)
    add(root)
    return graph(len(weights), edges), tuple(weights)


def forests(n, cap, low=1, offset=0):
    if not n:
        yield ()
        return
    for k in range(low, min(n, cap)+1):
        trees = rooted_trees(k)
        for j in range(offset if k == low else 0, len(trees)):
            for rest in forests(n-k, cap, k, j):
                yield (trees[j],) + rest


@lru_cache(None)
def rooted_trees(n):
    return tuple(forests(n-1, n-1))


def unrooted_trees(n):
    """Unordered branches at one centroid, or two equal rooted halves."""
    def build(root):
        edges = []

        def add(parent, branches):
            for child in branches:
                i = len(edges)+1
                edges.append((parent, i))
                add(i, child)
        add(0, root)
        check(len(edges) == n-1)
        return graph(n, edges)

    for root in forests(n-1, (n-1)//2):
        yield build(root)
    if n % 2 == 0:
        for L, R in combinations_with_replacement(rooted_trees(n//2), 2):
            yield build(L + (R,))


def profile(A, w):
    p, order = orient(A)
    s = sums(p, order, w)
    M = sum(w)
    return tuple(sorted(min(s[i], M-s[i]) for i in order[1:]
                        if len(A[i]) > 1 and len(A[p[i]]) > 1))


def frontier(profiles):
    # Every strict predecessor is lexicographically earlier, and is itself
    # preceded by a minimal element. Thus only the current minima need testing.
    minima = {}
    for a in sorted(set(profiles)):
        pa = tuple(accumulate(a))
        if not any(all(x <= y for x, y in zip(pb, pa)) for pb in minima.values()):
            minima[a] = pa
    return set(minima)


def threshold_test(a, profiles):
    def C(b, t):
        return sum(min(x, t) for x in b)
    return all(C(a, t) <= C(b, t) for t in set(a) for b in profiles)


def balanced_neighbours(tree):
    A, w = decode(tree)
    for u, row in enumerate(A):
        i = len(row)
        if i < 2 or not w[u]:
            continue
        p, order = orient(A, u)
        s = sums(p, order, w)
        for v in order[1:]:
            j = len(A[v])
            if i >= j or w[u] <= w[v]:
                continue
            branches = [z for z in A[v] if z != p[v]]
            for moving in combinations(branches, j-i):
                if sum(s[z] for z in moving) != w[u]-w[v]:
                    continue
                edges = [(z, u if z in moving else p[z]) for z in order[1:]]
                B = graph(len(A), edges)
                y = list(w)
                y[u], y[v] = y[v], y[u]
                check(profile(A, w) == profile(B, y), "unbalanced exchange")
                yield code(B, y)


def closure(seeds):
    reached = set(seeds)
    pending = list(seeds)
    while pending:
        for tree in balanced_neighbours(pending.pop()):
            if tree not in reached:
                reached.add(tree)
                pending.append(tree)
    return reached


def construct(internal, leaves):
    """Build rooted trees by admissible merges. Mark lex-minimizing orders."""
    all_codes, lex_codes = defaultdict(set), set()
    seen = set()

    def rec(I, L, lex):
        state = I, L, lex
        if state in seen:
            return
        seen.add(state)
        if len(I) == 1:
            d, w = I[0]
            check(len(L) == d)
            A, y = decode((w, tuple(z for g, z in L)))
            c = code(A, y)
            all_codes[profile(A, y)].add(c)
            if lex:
                lex_codes.add(c)
            return

        H = tuple(accumulate((m for m, z in L), initial=0))
        choices = [(w+H[d-1], d, w) for d, w in sorted(set(I))]
        best = min(choices)
        for item in choices:
            p, d, w = item
            if any(e <= d and q <= p and (e, q) != (d, p)
                   for q, e, z in choices):
                continue
            r = I.index((d, w))
            J = I[:r] + I[r+1:]
            boundary = L[d-2][0]
            start = [t for t, (m, z) in enumerate(L) if m < boundary]
            ties = [t for t, (m, z) in enumerate(L) if m == boundary]
            for chosen in combinations(ties, d-1-len(start)):
                mask = set(start).union(chosen)
                child = (w, tuple(sorted(z for t, (m, z) in enumerate(L) if t in mask)))
                remain = [x for t, x in enumerate(L) if t not in mask]
                rec(J, tuple(sorted(remain+[(p, child)])), lex and item == best)

    rec(internal, tuple((x, (x, ())) for x in leaves), True)
    return all_codes, lex_codes


def verify_family(pairs, trees):
    counts["instances"] += 1
    counts["weighted classes"] += len(trees)
    internal = tuple((i, w) for i, w in pairs if i > 1)
    leaves = tuple(w for i, w in pairs if i == 1)
    M = sum(w for i, w in pairs)
    profiles = set(trees.values())
    minima = frontier(profiles)
    least = min(profiles)
    universal = len(minima) == 1
    check(universal == threshold_test(least, profiles), "thresholds", pairs)
    if not universal:
        check(len(pairs) >= 6, "smallest obstruction", pairs)
        counts["nonuniversal instances"] += 1
    counts["Pareto profiles"] += len(minima)
    W = {a: sum(s*(M-s) for s in a) for a in profiles}
    check({a for a in W if W[a] == min(W.values())} <= minima, "W", pairs)
    if W[least] != min(W.values()):
        counts["lex profile misses Wiener minimum"] += 1

    direct, lextrees = construct(internal, leaves)
    check(set(direct) <= profiles and frontier(direct) == minima, "frontier", pairs)
    check(lextrees and lextrees <= direct[least], "lex construction", pairs)
    check(all(trees.get(c) == a for a, cs in direct.items() for c in cs),
          "incorrect realization", pairs)
    all_best = defaultdict(set)
    for c, a in trees.items():
        if a in minima:
            all_best[a].add(c)
    for a, cs in all_best.items():
        check(closure(direct[a]) == cs, "balanced closure", pairs, a)
        counts["classes requiring balanced moves"] += len(cs-direct[a])
    check(closure(lextrees) == all_best[least], "lex closure", pairs)

    H = tuple(accumulate(leaves, initial=0))
    margins = [H[j-1]-H[i-1]-(a-b) for i, a in internal
               for j, b in internal if i < j]
    if all(z >= 0 for z in margins):
        counts["compatible instances"] += 1
        check(universal and set(direct) == {least}, "compatibility", pairs)
        if all(z > 0 for z in margins):
            check(direct[least] == all_best[least], "strict case", pairs)
    if len(pairs) == 6 and internal == ((2,4), (2,4), (3,2)) and leaves == (1,1,4):
        check(W == {(5,5):110, (5,8):119, (4,8):112, (5,7):118}, "table")
        check(minima == {(5,5), (4,8)}, "example")
        counts["six-vertex table"] += 1


def merged(order, leaves):
    """Compute profiles from a prescribed order, independent of graph routines."""
    active = list(leaves)
    M = sum(active)+sum(w for d, w in order)
    cuts = []
    for d, w in order[:-1]:
        active.sort()
        p = w+sum(active[:d-1])
        cuts.append(min(p, M-p))
        active = active[d-1:]+[p]
    check(len(active) == order[-1][0])
    return tuple(sorted(cuts))


def witnesses():
    total = Counter()
    for L, i, a, b in product((1, 2, 4), range(2, 8), range(11), range(7)):
        A = (i, a)
        if a > b:
            B = (i, b)
            x, y = merged((A, A, B), [L]*(3*i-4)), merged((B, A, A), [L]*(3*i-4))
            check(x[0] > y[0] and x[1] == y[1], "same degree", L, A, B)
            total["same degree"] += 1
        for j in range(i+1, 10):
            B = (j, b)
            m = 2*i+j-4
            if a-b > (j-i)*L:
                x, y = merged((A, A, B), [L]*m), merged((B, A, A), [L]*m)
                check(x[0] > y[0] and x[1] == y[1], "bound", L, A, B)
                total["violated bound"] += 1
            if i == 2 and a == 0:
                x = merged([B]*(j-1)+[A], [L]*(2+(j-1)*(j-2)))
                check(max(x) > L)
                total["zero degree-two case"] += 1
                continue
            r = 0
            t = L
            while a+(i-1)*t >= b+(j-1)*t:
                t = b+(j-1)*t
                r += 1
            m0 = m*(j-1)**r
            initial = [B]*((m0-m)//(j-2))
            x = merged(initial+[B, A, A], [L]*m0)
            y = merged(initial+[A, A, B], [L]*m0)
            check(all(u >= v for u, v in zip(x, y)) and x != y,
                  "degree priority", L, A, B)
            total["higher degree first"] += 1
    print("priority witnesses", dict(total), flush=True)


def exhaustive(limit):
    shapes = (0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159)
    models = (((1, 4), (0, 3)), ((1, 4), (2, 4)), ((1, 2), (0, 1)))
    for n in range(3, limit+1):
        degrees = defaultdict(list)
        unlabelled = 0
        for A in unrooted_trees(n):
            degrees[tuple(sorted(map(len, A)))].append(A)
            unlabelled += 1
        if n < len(shapes):
            check(shapes[n] == unlabelled, "tree count", n, unlabelled)
        before = counts.copy()
        for lm, im in models:
            for group in degrees.values():
                families = defaultdict(dict)
                for A in group:
                    check(len(A) == n)
                    d = tuple(map(len, A))
                    for w in product(*(lm if z == 1 else im for z in d)):
                        counts["assignments"] += 1
                        c = code(A, w)
                        key = tuple(sorted(zip(d, w)))
                        if c not in families[key]:
                            families[key][c] = profile(A, w)
                for pairs, trees in families.items():
                    verify_family(pairs, trees)
        check(counts["assignments"]-before["assignments"] == len(models)*unlabelled*2**n)
        print("n", n, "shapes", unlabelled, dict(counts-before), flush=True)
    if limit >= 6:
        check(counts["six-vertex table"] == 1)
    print("totals over the three models (counted separately)", dict(counts), flush=True)


if __name__ == "__main__":
    witnesses()
    exhaustive(int(sys.argv[1]) if len(sys.argv) > 1 else 10)
    print("All checks passed.")

