"""Exact finite checks for 'Weighted distances on trees with prescribed degrees'.

Run python check_weighted.py [tree_order [binary_order [gap_order]]].
The defaults are 18, 10 and 28. No packages or network are required.

All comparisons use integer or rational arithmetic. For ordinary, terminal,
and degree-based masses, check every second minimizer by unlabelled trees.
For small orders also enumerate all binary mass assignments on all trees,
testing the paired, free and zero-mass cases. A separate partition enumeration
checks every pair of comparable lists up to gap_order with equal leaf count.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import sys


def check(test, *details):
    if not test:
        raise ArithmeticError(details)


counts = Counter()


# Graphs are symmetric tuples of neighbour tuples. A weighted isomorphism
# class is represented by the least encoding at a centroid.
def graph(n, edges):
    rows = [[] for _ in range(n)]
    for i, j in edges:
        rows[i].append(j)
        rows[j].append(i)
    return tuple(tuple(sorted(row)) for row in rows)


def edges(A):
    return [(i, j) for i, row in enumerate(A) for j in row if i < j]


def orient(A, root=0):
    p = [None] * len(A)
    p[root] = -1
    queue = [root]
    for i in queue:
        for j in A[i]:
            if p[j] is None:
                p[j] = i
                queue.append(j)
    return p, queue


def rooted_code(A, w, i, parent=-1):
    return w[i], tuple(sorted(rooted_code(A, w, j, i) for j in A[i] if j != parent))


def code(A, w):
    n = len(A)
    p, order = orient(A)
    check(len(order) == n and sum(map(len, A)) == 2*n-2, "not a tree")
    sizes = [1] * n
    for i in reversed(order[1:]):
        sizes[p[i]] += sizes[i]
    return min(rooted_code(A, w, i) for i in order if 2*(n-sizes[i]) <= n
               and all(2*sizes[j] <= n for j in A[i] if j != p[i]))


def greedy(deg):
    es = []
    for i, d in enumerate(deg):
        check(i <= len(es), "invalid breadth-first list", deg)
        for _ in range(d-(i > 0)):
            es.append((i, len(es)+1))
    check(len(es) == len(deg)-1)
    return graph(len(deg), es)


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
        es = []

        def add(parent, branches):
            for child in branches:
                i = len(es)+1
                es.append((parent, i))
                add(i, child)
        add(0, root)
        check(len(es) == n-1)
        return graph(n, es)

    for root in forests(n-1, (n-1)//2):
        yield build(root)
    if n % 2 == 0:
        for L, R in combinations_with_replacement(rooted_trees(n//2), 2):
            yield build(L + (R,))


# Spectral comparisons. On positive coordinates D diag(w) is similar to
# sqrt(W) D sqrt(W). The latter is strictly negative on the hyperplane
# sum(sqrt(w_i) x_i)=0, by the edge cut formula and the nesting of branches.
# Thus it has just one positive eigenvalue, simple, and all others negative.
def image(order, p, w, x):
    a = [u*v for u, v in zip(w, x)]
    for i in reversed(order[1:]):
        a[p[i]] += a[i]
    y = [0] * len(w)
    y[order[0]] = sum(a) - a[order[0]]
    for i in order[1:]:
        y[i] = y[p[i]] + a[order[0]] - 2*a[i]
    return y


def characteristic(A, w):
    """Monic characteristic polynomial, descending coefficients, by traces."""
    p, order = orient(A)
    support = [i for i, t in enumerate(w) if t]
    traces = [None] + [0] * len(support)
    for i in support:
        x = [0] * len(A)
        x[i] = 1
        for j in range(1, len(traces)):
            x = image(order, p, w, x)
            traces[j] += x[i]
    coeff = [1]
    for k in range(1, len(traces)):
        z = -sum(coeff[k-j] * traces[j] for j in range(1, k+1))
        check(z % k == 0, "Newton identity")
        coeff.append(z//k)
    check(coeff[-1] < 0)
    return coeff


def common_root(P, Q):
    """Their monic gcd has negative constant term exactly for a common Perron root."""
    a, b = list(map(F, P)), list(map(F, Q))
    while b:
        while len(a) >= len(b):
            z = a[0] / b[0]
            for j, c in enumerate(b):
                a[j] -= z*c
            while a and a[0] == 0:
                a.pop(0)
        a, b = b, a
    return a[-1] / a[0] < 0


class Radius:
    """Certified lower/upper bounds from positive integer vector ratios."""
    def __init__(self, A, w):
        self.A, self.w = A, w
        self.p, self.order = orient(A)
        self.active = [i for i, t in enumerate(w) if t]
        check(len(self.active) >= 2)
        self.x = [1] * len(A)
        self.shift = None
        self.iters = 0
        self.poly = None
        self.step()

    def step(self):
        self.iters += 1
        check(self.iters <= 600, "convergence", self.A, self.w)
        x = self.x
        y = image(self.order, self.p, self.w, x)
        i = j = self.active[0]
        for t in self.active[1:]:
            if y[t] * x[i] < y[i] * x[t]:
                i = t
            if y[t] * x[j] > y[j] * x[t]:
                j = t
        self.a, self.b, self.c, self.d = y[i], x[i], y[j], x[j]
        if self.shift is None:
            # A scalar shift accelerates convergence, also for a two-point support.
            self.shift = max(1, (y[i]+y[j])//4)
        self.x = [u+self.shift*v for u, v in zip(y, x)]

    def bounds(self, digits=14):
        while (self.c*self.b - self.a*self.d) * 10**digits > self.a*self.d:
            self.step()
        return self.a, self.b, self.c, self.d

    def charpoly(self):
        if self.poly is None:
            self.poly = characteristic(self.A, self.w)
        return self.poly

    def compare(self, other):
        checked = False
        while True:
            if self.a*other.d > self.b*other.c:
                return 1
            if other.a*self.d > other.b*self.c:
                return -1
            if self.a*self.d == self.b*self.c and other.a*other.d == other.b*other.c:
                return 0
            if not checked and min(self.iters, other.iters) > 42:
                checked = True
                counts["polynomial gcds"] += 1
                if common_root(self.charpoly(), other.charpoly()):
                    return 0
            if self.iters <= other.iters:
                self.step()
            else:
                other.step()


def exchange(w, u, v):
    new = list(w)
    new[u], new[v] = w[v], w[u]
    return tuple(new)


def candidates(A, w, paired):
    """Return all nonoptimal codes in the list of Theorem 6."""
    n, E = len(A), edges(A)
    out = set()
    raw = 0
    # The other tree reconnection of a disjoint pair of edges.
    for j, (u, a) in enumerate(E):
        for k in range(j):
            v, b = E[k]
            if len({u, a, v, b}) != 4:
                continue
            rem = E[:k] + E[k+1:j] + E[j+1:]
            for es in [[(u, v), (a, b)], [(u, b), (a, v)]]:
                H = graph(n, rem+es)
                if len(orient(H)[1]) == n:
                    raw += 1
                    out.add(code(H, w))
                    break
            else:
                check(False, "cannot reconnect")
    # Mass and degree exchanges.
    for u, v in combinations(range(n), 2):
        if w[u] != w[v] and (not paired or len(A[u]) == len(A[v])):
            raw += 1
            out.add(code(A, exchange(w, u, v)))
        if len(A[u]) == len(A[v]):
            continue
        if len(A[u]) < len(A[v]):
            u, v = v, u
        p, _ = orient(A, u)
        first = v
        while p[first] != u:
            first = p[first]
        available = [a for a in A[u] if a != first]
        amount = len(A[u])-len(A[v])
        check(len(available) >= amount and available == sorted(available))
        raw += 1
        # A is the greedy tree with canonical BFS labels.
        moved = set(available[-amount:])
        new = [(a, b) for a, b in E if not
               (a == u and b in moved or b == u and a in moved)]
        H = graph(n, new+[(v, i) for i in moved])
        out.add(code(H, exchange(w, u, v) if paired else w))
    check(raw <= (n-1)*(3*n-2)//2)
    out.discard(code(A, w))
    return out


def verify_second(A, w, realizations, paired=True):
    """Compute the exact candidate minimum. Every outsider must exceed it."""
    cc = candidates(A, w, paired)
    g = code(A, w)
    check(g in realizations and cc <= realizations.keys(), "invalid candidate", A, w)
    if not cc:
        check(len(realizations) == 1, "empty list", A, w)
        return
    best, ties = None, 0
    for k in cc:
        val = Radius(*realizations[k])
        result = -1 if best is None else val.compare(best)
        if result < 0:
            best, ties = val, 1
        elif result == 0:
            ties += 1
    check(Radius(A, w).compare(best) < 0, "greedy minimum", A, w)
    best.bounds(10)
    for k, data in realizations.items():
        if k != g and k not in cc:
            check(Radius(*data).compare(best) > 0, "missed runner-up", data, A, w)
            counts["noncandidate comparisons"] += 1
    counts["families with a second value"] += 1
    counts["candidate classes"] += len(cc)
    counts["second classes"] += ties
    counts["tied families"] += ties > 1


def deterministic_checks(families):
    def terminal(d):
        return int(d == 1)

    def ordinary(d):
        return 1

    def boundary(d):
        return 1 if d == 1 else (3-d) % 4

    for deg, trees in families.items():
        if len(trees) == 1:
            continue
        G = greedy(deg)
        for weight in (terminal, ordinary, boundary):
            realized = {}
            for A in trees:
                w = tuple(weight(len(row)) for row in A)
                realized[code(A, w)] = A, w
            check(len(realized) == len(trees))
            verify_second(G, tuple(map(weight, deg)), realized)
            counts["degree-based families"] += 1


def extensions(pairs):
    """Generate legal breadth-first linear extensions of the partial order."""
    types = sorted(set(pairs))
    mu = sorted(w for d, w in pairs if d == 1)
    H = {d: sum(mu[:d-1]) for d, w in types}
    remaining = Counter(pairs)
    before = {(d, w): [u for u in types if u != (d, w) and u[0] >= d
                        and u[1]+H[u[0]] >= w+H[d]] for d, w in types}

    def visit(order, queued):
        if len(order) == len(pairs):
            check(queued == 0)
            d, w = zip(*order)
            yield code(greedy(d), w)
        elif queued > 0:
            for t in types:
                if remaining[t] and not any(remaining[u] for u in before[t]):
                    remaining[t] -= 1
                    yield from visit(order + [t], queued + t[0] - 1 - bool(order))
                    remaining[t] += 1
    return set(visit([], 1))


def free_support(A, w):
    active = [i for i, m in enumerate(w) if m]
    index = {v: i for i, v in enumerate(active)}
    H = graph(len(active), [(index[u], index[v]) for u, v in edges(A)
                            if u in index and v in index])
    if len(orient(H)[1]) < len(active):
        return None
    return code(H, tuple(w[i] for i in active))


def binary_checks(families):
    for deg, trees in families.items():
        G, n = greedy(deg), len(deg)
        paired, free, sparse, arbitrary = [defaultdict(dict) for _ in range(4)]
        for A in trees:
            d = tuple(map(len, A))
            for bits in product(range(2), repeat=n):
                counts["binary assignments"] += 1
                w = tuple(1+b for b in bits)
                key = code(A, w)
                paired[tuple(sorted(zip(d, w), reverse=True))][key] = A, w
                free[sum(bits)][key] = A, w
                if sum(bits) >= 2:
                    sparse[sum(bits)][code(A, bits)] = A, bits
                u = tuple(3*b + (t == 1) for b, t in zip(bits, d))
                arbitrary[tuple(sorted(zip(d, u), reverse=True))][code(A, u)] = A, u

        for pairs, pool in paired.items():
            verify_second(G, tuple(w for d, w in pairs), pool)
        for k, pool in free.items():
            verify_second(G, (2,)*k + (1,)*(n-k), pool, paired=False)
        for k, pool in sparse.items():
            w = (1,)*k + (0,)*(n-k)
            wanted = free_support(G, w)
            best = Radius(G, w)
            best.bounds(10)
            for A, m in pool.values():
                if free_support(A, m) != wanted:
                    check(Radius(A, m).compare(best) > 0, "support", A, m)
                else:
                    counts["optimal zero-mass classes"] += 1
        for pairs, pool in arbitrary.items():
            allowed = extensions(pairs)
            check(allowed and allowed <= pool.keys(), "extensions", pairs)
            mu = sorted(w for d, w in pairs if d == 1)
            H = {d: sum(mu[:d-1]) for d, w in pairs}
            if all(w + H[d] >= v + H[e] for (d, w), (e, v) in zip(pairs, pairs[1:])):
                verify_second(G, tuple(w for d, w in pairs), pool)
                counts["compatible mixed families"] += 1
                if any(w + mu[0]*d < v + mu[0]*e
                       for (d, w), (e, v) in zip(pairs, pairs[1:])):
                    counts["newly compatible mixed families"] += 1
            best = None
            for k in allowed:
                val = Radius(*pool[k])
                if best is None or val.compare(best) < 0:
                    best = val
            for k in pool.keys()-allowed:
                check(Radius(*pool[k]).compare(best) > 0, "order", pairs, pool[k])
                counts["excluded paired classes"] += 1
        counts["binary paired families"] += len(paired)
        counts["binary free families"] += len(free)
        counts["zero-mass families"] += len(sparse)
        counts["arbitrary paired families"] += len(arbitrary)


def partitions(total, cap):
    if total == 0:
        yield ()
    else:
        for k in range(min(cap, total), 0, -1):
            for rem in partitions(total-k, k):
                yield (k,) + rem


def gap_checks(n):
    """Every comparable pair, not only covers. No floating-point radicals."""
    families = defaultdict(list)
    for part in partitions(n-2, n-2):
        m = n-len(part)
        if m < 4:
            continue
        degrees = tuple(x+1 for x in part)+(1,)*m
        T = greedy(degrees)
        w = (0,)*len(part)+(1,)*m
        lower_num, lower_den, upper_num, upper_den = Radius(T, w).bounds()
        families[m].append((part, lower_num, lower_den, upper_num, upper_den))
        counts["gap degree lists"] += 1

    for m, group in families.items():
        # Partitions are in reverse lexicographic order. Earlier entries
        # are the only possible candidates for the majorizing list.
        for (to, _, _, c, d), (old, a, b, _, _) in combinations(group, 2):
            diff = 0
            for u, v in zip(to, old):
                diff += u-v
                if diff < 0:
                    break
            else:
                check(diff == 0)
                k = sum(max(0, u-v) for u, v in zip(to, old))
                check(k > 0)
                if len(old) == 2 and old[0] == old[1] and k == 1:
                    h = m//2
                    check(old == (h, h) and to == (h+1, h-1))
                    # The two positive quadratic roots are
                    # m-2+sqrt(m^2+5ab) for leaf groups a,b.
                    for l, r in (old, to):
                        A = greedy((l+1, r+1)+(1,)*m)
                        check(1 in A[0] and len(A[0]) == l+1 and len(A[1]) == r+1)
                        X, Y, Z, W = 2*(l-1), 3*r, 3*l, 2*(r-1)
                        check(X+W == 2*(m-2))
                        check((X-W)**2+4*Y*Z == 4*(m*m+5*l*r))
                    check(4*(m*m+5*to[0]*to[1]) == 9*m*m-20)
                    counts["sharp equalities"] += 1
                    continue
                # Certify (a/b-c/d)/k > (3m-sqrt(9m^2-20))/2.
                denominator = b*d*k
                lhs = 3*m*denominator-2*(a*d-b*c)
                check(lhs < 0 or lhs*lhs < (9*m*m-20)*denominator**2,
                      "gap", old, to, m)
                counts["strict comparable pairs"] += 1


def interval_witnesses():
    """At p=2 test each type of violation, including the all-important i=1 case."""
    for j in range(2, 7):
        for i in range(1, j):
            D = max(j, 3)
            h = 4 if j <= 3 else 3
            # Number of vertices of a full D-regular tree at depth < a.
            def prefix(a):
                return 1+D*sum((D-1)**k for k in range(a-1))
            if j == 2:
                num = prefix(h-1)
                last = prefix(h)-num
                seq = (D,)*num + (2,)*last + (1,)*last
            else:
                num = prefix(h)
                last = prefix(h+1)-num
                seq = (j,)*num+(i,)+(1,)*(last+i-2)
            T = greedy(seq)
            p, order = orient(T)
            u = seq.index(i)
            b = p[u]
            v = next(t for t in order if t != b and p[t] == p[b])
            check(seq[v] == j)
            selected = [a for a in T[v] if a != p[v]][:j-i]
            check(all(seq[a] == 1 for a in selected))
            w = tuple(j-i+2 if t == u else int(d == 1) for t, d in enumerate(seq))
            check(w[u]-w[v] > (j-i)*min(w[t] for t, d in enumerate(seq) if d == 1))
            p1 = p.copy()
            for t in selected:
                p1[t] = u
            H = graph(len(T), [(p1[t], t) for t in order[1:]])
            wp = exchange(w, u, v)
            check(sorted(zip(seq, w)) == sorted(zip(map(len, H), wp)))
            check(Radius(H, wp).compare(Radius(T, w)) < 0, "interval", i, j)
            counts["adverse intervals"] += 1


def constants():
    """Exact scalar evaluations used in Sections 8 and 9."""
    h, B, Z = F(173, 100), F(1, 5), F(1, 4)
    check(h*h*Z*Z-3*h+5 < 0)
    check(-4+4*h*Z**2+4*h*Z**2+4*h*Z/5 < 0)
    check(32/F(7, 2)**3 < 8*h*F(3, 4)**2)
    check(4*F(7, 4)**2*F(1, 2) <= F(5, 2)**2)
    check(F(1, 2)*(1-Z) > F(25, 16)*Z**2)
    for z, val in [(0, F(1, 250)), (Z, F(14891, 1960000))]:
        A = 4-2*z
        a = F(1, 2)+F(1, A)
        result = (4*A-4*h*z*z)*a*a-4*h*z*B*a-(1+B*B)*h*(A+1)
        check(result == val and val > 0)
    for a, k, val in [(F(3, 2), h, F(12019, 3200)),
                      (F(3, 4), h-1, F(15739, 64000)),
                      (1, h-F(2, 5), F(971, 4000))]:
        check(2*a*a > (1+B*B)*k)
        result = (4-k/8)*a*a-k*a/10-(1+B*B)*k*F(5, 2)
        check(result == val and val > 0)

    # The determinant expansion is a polynomial identity. The tensor-grid
    # size below exceeds its degree in each respective variable.
    for D, P, a, k, b, z, B in product(range(1, 4), range(1, 4), range(1, 4),
                                      range(1, 4), range(1, 4), range(1, 4), range(1, 4)):
        A = P-F(D*k*k, 2)
        lhs = (P-b*z*z)*(2*D*a*a-b*(1+B*B))-(D*k*a+b*B*z)**2
        rhs = 2*D*A*a*a-b*((1+B*B)*P+2*D*a*a*z*z+2*D*k*a*B*z)+b*b*z*z
        check(lhs == rhs)

    # Exercise the polynomial branch even on runs with no tied families.
    A = greedy((3, 1, 1, 1))
    P = characteristic(A, (0, 1, 1, 1))
    Q = characteristic(A, (1, 1, 1, 1))
    check(P == [1, 0, -12, -16])
    check(common_root(P, [1, -4]) and not common_root(P, Q))
    print("Exact scalar identities and comparison tests passed.", flush=True)


def main(tree_order=18, binary_order=10, gap_order=28):
    constants()
    interval_witnesses()
    print("All interval witnesses passed.", flush=True)
    expected = [0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301,
                3159, 7741, 19320, 48629, 123867, 317955, 823065]
    for n in range(2, max(tree_order, binary_order)+1):
        families = defaultdict(list)
        for A in unrooted_trees(n):
            families[tuple(sorted(map(len, A), reverse=True))].append(A)
        total = sum(map(len, families.values()))
        if n < len(expected):
            check(total == expected[n], "tree count", n, total)
        check(len(families) == sum(1 for _ in partitions(n-2, n-2)))
        counts["trees"] += total
        if n <= binary_order:
            binary_checks(families)
        if n <= tree_order:
            deterministic_checks(families)
        print(f"order {n:2d}: {total:6d} trees, {len(families):4d} degree lists"
              + (" (including all binary assignments)" if n <= binary_order else ""),
              flush=True)
    for n in range(2, gap_order+1):
        gap_checks(n)
        if n % 5 == 0 or n == gap_order:
            print(f"Majorization checked through order {n}.", flush=True)
    for key, val in sorted(counts.items()):
        print(f"{key}: {val}")
    print("PASS. All inequalities were certified by integer or rational arithmetic.")


if __name__ == "__main__":
    main(*map(int, sys.argv[1:]))
