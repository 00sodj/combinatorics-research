"""Independent integer checks for the tree inequalities in the accompanying note.

Usage: python check_trees.py [maximum_order] [maximum_spider_leaves]
The defaults are 18 and 1024. No third-party packages or network are needed.
All mathematical comparisons are exact. The finite checks supplement the proof.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
import sys


def require(condition, *details):
    if not condition:
        raise ArithmeticError(details)


# An unlabelled rooted tree is a tuple of children, in size and index order.
@lru_cache(maxsize=None)
def rooted(n):
    return tuple(forests(n - 1, n - 1))


def forests(total, cap, start=1, first=0):
    """Generate each multiset of rooted branches once."""
    if total == 0:
        yield ()
        return
    for k in range(start, min(total, cap) + 1):
        pool = rooted(k)
        for j in range(first if k == start else 0, len(pool)):
            for rest in forests(total - k, cap, k, j):
                yield (pool[j],) + rest


def free_trees(n):
    """One centroid with small branches, or two centroids joined by an edge."""
    for branches in forests(n - 1, (n - 1) // 2):
        yield branches
    if n % 2 == 0:
        for left, right in combinations_with_replacement(rooted(n // 2), 2):
            yield left + (right,)


def parents(tree):
    par = []

    def visit(node, parent):
        v = len(par)
        par.append(parent)
        for child in node:
            visit(child, v)

    visit(tree, -1)
    return tuple(par)


def degree(par):
    out = [1] * len(par)
    out[0] = 0
    for p in par[1:]:
        out[p] += 1
    return tuple(out)


def greedy(seq):
    out = [-1]
    for i, d in enumerate(seq):
        out.extend([i] * (d if i == 0 else d - 1))
    require(len(out) == len(seq) and all(p < v for v, p in enumerate(out)))
    return tuple(out)


def signature(par):
    """Canonical code rooted at a centroid. Used only to identify isomorphism."""
    n = len(par)
    size = [1] * n
    adj = [[] for _ in par]
    for i in range(n - 1, 0, -1):
        p = par[i]
        size[p] += size[i]
        adj[i].append(p)
        adj[p].append(i)

    def encode(v, parent):
        return tuple(sorted(encode(z, v) for z in adj[v] if z != parent))

    return min(encode(v, -1) for v in range(n)
               if 2 * (n - size[v]) <= n
               and all(2 * size[z] <= n for z in adj[v] if z != par[v]))


def apply_matrix(par, weights, x):
    """Return D diag(weights) x by accumulating cut masses in both directions."""
    n = len(par)
    mass = [weights[i] * x[i] for i in range(n)]
    for v in range(n - 1, 0, -1):
        mass[par[v]] += mass[v]
    y = [sum(mass[1:])]
    for v in range(1, n):
        y.append(y[par[v]] + mass[0] - 2 * mass[v])
    return y


def leaf_weight(d):
    return int(d == 1)


def uniform_weight(d):
    return 1


def degree_weight(d):
    return d


def boundary_weight(d):
    # Successive drops as large as allowed, with both jumps and zero weights.
    return 1 if d == 1 else (3 - d) % 4


WEIGHTS = (leaf_weight, uniform_weight, degree_weight, boundary_weight)


def bounds(par, w):
    """Produce lower and upper Collatz-Wielandt bounds as integer fractions."""
    # On indices of positive weight the matrix is similar to sqrt(W) D sqrt(W).
    # Zero-weight indices make no contribution to subsequent products.
    active = [i for i, v in enumerate(w) if v]
    x = [1] * len(par)
    for _ in range(600):
        z = apply_matrix(par, w, x)
        low = high = active[0]
        for i in active[1:]:
            if z[i] * x[low] < z[low] * x[i]:
                low = i
            if z[i] * x[high] > z[high] * x[i]:
                high = i
        yield z[low], x[low], z[high], x[high]
        x = z
    raise ArithmeticError("insufficient iterations", par, w)


def upper_bound(par, w, digits=11):
    for a, b, c, d in bounds(par, w):
        if (c * b - a * d) * 10**digits <= a * d:
            return c, d


def verify_better(base, candidate, weights, base_bound):
    """Certify that candidate has strictly larger radius than the greedy base."""
    u, v = base_bound
    for a, b, c, d in bounds(candidate, weights):
        if a * v > b * u:
            return
        if (c * b - a * d) * 10**12 <= a * d:
            # In case the two values happen to be much closer than expected.
            u, v = upper_bound(*base, digits=22)
            require(c * v > d * u or a * v > b * u, candidate, weights, base)
            if a * v > b * u:
                return


def winners(m):
    k, s = divmod(m, 3)
    if s == 0 or (s == 1 and k > 12):
        return {k}
    if m == 37:
        return {12, 13}
    return {k + 1}


def spider_ratio(m, a):
    """rho / mean on an m-leaf spider of which a arms have length two.

    The triple (b, d, r) denotes (b + sqrt(d)) / r.
    """
    h = m + a - 3
    return m * h, m**2 * (h**2 + 8 * (m - 1) + a * (m - a)), 2 * (m - 1) * (m + a)


def sign(z):
    return (z > 0) - (z < 0)


def compare_radicals(left, right):
    """Exact sign of left - right for two positive radical triples."""
    b, d, r = left
    c, e, s = right
    shift, v, w = b * s - c * r, d * s**2, e * r**2
    # Sign of shift + sqrt(v) - sqrt(w).
    if shift < 0:
        return -compare_radicals(right, left)
    if shift == 0:
        return sign(v - w)
    h = w - v - shift**2
    if h < 0:
        return 1
    return sign(4 * shift**2 * v - h**2)


def check_spiders(limit):
    count = 0
    for m in range(3, limit + 1):
        expected = winners(m)
        best = spider_ratio(m, min(expected))
        for a in range(m + 1):
            result = compare_radicals(spider_ratio(m, a), best)
            require(result == (0 if a in expected else -1), m, a, result)
            count += 1
    print(f"spiders: {count} exact comparisons, 3 <= m <= {limit}", flush=True)


def check_spread(par, deg, is_greedy, totals):
    w = tuple(map(leaf_weight, deg))
    m = sum(w)
    if m <= 2:
        return
    transmission = apply_matrix(par, w, [1] * len(par))
    rows = [t for t, weight in zip(transmission, w) if weight]
    h, H, total = min(rows), max(rows), sum(rows)
    if is_greedy:
        require(H - h <= m - 2, "greedy spread", par)
    if H - h > m - 2:
        return
    totals["spread"] += 1
    require(total <= 2 * (m - 1) * (h - m + 2), "row bound", par)
    # Identify the equality shapes by the paths from the unique branch vertex.
    eq = False
    if max(deg) == m and deg.count(2) in winners(m):
        centre = deg.index(m)
        distance = apply_matrix(par, [int(i == centre) for i in range(len(par))],
                                [1] * len(par))
        eq = max(distance) == 2
    best = spider_ratio(m, min(winners(m)))
    if eq:
        require(is_greedy, "equality tree is not greedy", par)
        exact = spider_ratio(m, deg.count(2))
        require(compare_radicals(exact, best) == 0, "spider tie", par)
        totals["equality"] += 1
        return
    for a, b, c, d in bounds(par, w):
        if compare_radicals((c * m, 0, d * total), best) < 0:
            return
        require(compare_radicals((a * m, 0, b * total), best) < 0, "error bound", par)


def check_trees(limit):
    # Small-order reference counts of unlabelled free trees (OEIS A000055).
    expected = [0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301,
                3159, 7741, 19320, 48629, 123867, 317955, 823065]
    totals = Counter()
    for n in range(2, limit + 1):
        cache = {}
        bases_seen = set()
        count = 0
        for tree in free_trees(n):
            par = parents(tree)
            deg = degree(par)
            seq = tuple(sorted(deg, reverse=True))
            if seq not in cache:
                root = greedy(seq)
                data = []
                for weight in WEIGHTS:
                    w = tuple(map(weight, seq))
                    data.append((w, upper_bound(root, w)))
                cache[seq] = (root, signature(root), data)
            base, key, records = cache[seq]
            is_greedy = signature(par) == key
            if is_greedy:
                require(seq not in bases_seen, "duplicate greedy", seq)
                bases_seen.add(seq)
            else:
                for weight, (w, certified_upper) in zip(WEIGHTS, records):
                    verify_better((base, w), par, tuple(map(weight, deg)), certified_upper)
                    totals["strict"] += 1
            check_spread(par, deg, is_greedy, totals)
            count += 1
        require(len(bases_seen) == len(cache), "missing greedy tree", n)
        if n < len(expected):
            require(count == expected[n], "wrong tree count", n, count)
        totals["trees"] += count
        totals["sequences"] += len(cache)
        print(f"n={n:2d}: {count:7d} trees, {len(cache):4d} degree sequences", flush=True)
    print(dict(sorted(totals.items())), flush=True)


def counterexample_checks():
    """Degree weights violating the criterion can reverse the comparison."""
    # A complete tree with k+1 children at the root and k elsewhere,
    # followed by one extra internal vertex of degree k.
    for k in (2, 3, 4, 5):
        h = 3
        n = 1 + (k + 1) * sum(k**j for j in range(h))
        u = n - (k + 1) * k**(h - 1)
        seq = (k + 1,) * u + (k,) + (1,) * (n + k - u - 2)
        g = greedy(seq)
        other = list(g)
        other[u + k] = u
        require(tuple(sorted(degree(other), reverse=True)) == seq, "different sequences")
        w = lambda d: 3 if d == k else 1
        # w(k) - w(k+1) = 2 > w(1). The alternative must be better here.
        v = tuple(map(w, degree(other)))
        high = upper_bound(other, v)
        verify_better((other, v), g, tuple(map(w, seq)), high)
        print(f"criterion violated: k={k}, order={len(g)}, alternative strictly better",
              flush=True)


def ordinary_error_checks():
    """Direct check of the ordinary counterexample and the restricted polynomial."""
    seq = (9,) + (2,) * (14 * 9) + (1,) * 9
    par = greedy(seq)
    n = len(par)
    assert n == 136
    ones = [1] * n
    centre = [1] + [0] * (n - 1)
    depth = apply_matrix(par, centre, ones)
    f = [10 + h for h in depth]
    normsquared = sum(v * v for v in f)
    rowsum = sum(apply_matrix(par, ones, ones))
    value = sum(v * t for v, t in zip(f, apply_matrix(par, ones, f)))
    margin = 47 * n * value - 50 * rowsum * normsquared
    require((rowsum, normsquared, value, margin) ==
            (271440, 46360, 98458416, 148275072), "ordinary error witness")
    print(f"ordinary 136-vertex witness: exact margin {margin}", flush=True)

    # Both sides have degree <= 4 in each indeterminate. The grid identity is
    # therefore an exact verification of the polynomial identity in Section 8.
    for x in range(5):
        for y in range(5):
            a, b = x + 1, y + 1
            n = 1 + 2 * a + b
            v = 3 * a + b
            total = 2 * (v * (n - 1) - 2 * a)
            sq = (v**2 + b * (v + n - 2)**2 + a * (v + n - 4)**2
                  + a * (v + 2*n - 6)**2)
            poly = (36 + 108*x + 73*x**2 + 20*x**3 + 20*x**4
                    + (44 + 70*x + 58*x**2 + 28*x**3)*y
                    + (21 + 36*x + 17*x**2)*y**2 + (6 + 6*x)*y**3 + y**4)
            require(17 * total**2 - 16 * n * sq == 4 * poly, x, y)
    print("ordinary restricted-family polynomial: identity verified", flush=True)


if __name__ == "__main__":
    maximum_order = int(sys.argv[1]) if len(sys.argv) > 1 else 18
    spider_limit = int(sys.argv[2]) if len(sys.argv) > 2 else 1024
    check_spiders(spider_limit)
    counterexample_checks()
    ordinary_error_checks()
    check_trees(maximum_order)
    print("PASS. Only integer arithmetic was used for the comparisons.")
