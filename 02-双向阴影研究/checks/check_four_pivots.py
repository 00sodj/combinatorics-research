"""Integer checks for the four-mark comparison. Python 3.10 or later."""
from collections import Counter, deque
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, prod


K_SIDE = {(0, 0): F(2), (0, 1): F(3), (0, 2): F(4),
          (1, 1): F(9, 2), (1, 2): F(11, 2), (2, 2): F(22, 3)}


def central(n):
    return comb(2*n, n)


def catalan(n):
    return central(n)//(n+1)


def numerical_bounds():
    cutoff = 2_000
    eps, K = F(1, 25), F(22, 3)
    assert F(5, 4)**2 * F(2, cutoff) < eps**2
    assert 1/(4-F(2, cutoff+1)) <= F(251, 1000)
    assert (1-eps)/8 >= eps/2
    for (j, u), left in K_SIDE.items():
        right = K_SIDE[2-u, 2-j]
        assert (left-1)*(right-1) <= F(49, 4)
        assert 1/(4*(left-1)*(right-1)) >= eps/2
    assert F(252, 1000)+eps < F(1, 3)
    for p in range(2, 101):
        c, d = p+1, p+2
        a = F(catalan(d)-catalan(c)-catalan(p),
              central(d)-2*central(c)-2*central(p))
        assert a == F(11*p+13, 6*(p+1)*(p+3))
        assert 4*p*a < K
        assert F(catalan(d)-catalan(c), central(d)-2*central(c)) == F(3, 2*(d+1))
        assert 3*catalan(p) <= catalan(d)-catalan(c)
        for e in range(1, 4):
            for n in range(e, p+e):
                num = sum(catalan(n-l-1)*catalan(l) for l in range(e))
                den = 2*sum(catalan(n-l-1)*central(l) for l in range(e))
                assert (e+1)*num >= den
    print("Fixed constants and positive-word counts pass.")


@lru_cache(None)
def bridges(m):
    """Exact counts indexed by sign word and set of returns."""
    law = Counter()
    for up in combinations(range(2*m), m):
        up = set(up)
        z, x, zeros = 0, 0, 1
        for t in range(2*m):
            z += 1 if t in up else -1
            if t % 2 == 0 and z > 0:
                x |= 1 << (t//2)
            if z == 0:
                zeros |= 1 << ((t+1)//2)
        assert z == 0
        law[x, zeros] += 1
    assert sum(law.values()) == central(m)
    return law


def dominates(lower, upper):
    """Transport masses upward, allowing one sign increase per lattice edge."""
    size = len(lower)
    sa, sb = sum(lower), sum(upper)
    assert size == len(upper) and size & (size-1) == 0 and sa*sb
    excess = [x*sb - y*sa for x, y in zip(lower, upper)]
    need = sum(max(x, 0) for x in excess)
    if not need:
        return True
    source, sink = size, size+1
    graph = [[] for _ in range(size+2)]

    def add(v, w, cap):
        edge = [w, cap, None]
        back = [v, 0, edge]
        edge[2] = back
        graph[v].append(edge)
        graph[w].append(back)

    for x in range(size):
        if excess[x] > 0:
            add(source, x, excess[x])
        if excess[x] < 0:
            add(x, sink, -excess[x])
        missing = size-1-x
        while missing:
            bit = missing & -missing
            add(x, x+bit, need)
            missing -= bit

    while need:
        dist = [-1]*(size+2)
        dist[source] = 0
        todo = deque([source])
        while todo:
            v = todo.popleft()
            for w, rem, _ in graph[v]:
                if rem and dist[w] < 0:
                    dist[w] = dist[v]+1
                    todo.append(w)
        if dist[sink] < 0:
            return False
        current = [0]*(size+2)

        def push(v, amount):
            if v == sink:
                return amount
            while current[v] < len(graph[v]):
                arc = graph[v][current[v]]
                w, rem, back = arc
                if rem and dist[w] == dist[v]+1:
                    placed = push(w, min(amount, rem))
                    if placed:
                        arc[1] -= placed
                        back[1] += placed
                        return placed
                current[v] += 1
            return 0

        while need:
            moved = push(source, need)
            if not moved:
                break
            need -= moved
    return True


def order_and_density():
    assert dominates([1, 0], [0, 1])
    assert not dominates([0, 1], [1, 0])
    assert not dominates([0, 0, 1, 0], [0, 1, 0, 0])
    checks = words = 0
    largest, witness = F(0), None
    for p in range(2, 8):
        for u in range(p, p+3):
            for j in range(p, u+1):
                for start in range(p, u+1):
                    mask = (1 << u)-(1 << start)
                    x_all = [0]*(1 << j)
                    x_minus = [0]*(1 << j)
                    for (x, zeros), weight in bridges(u).items():
                        if zeros & mask:
                            continue
                        word = x % (1 << j)
                        x_all[word] += weight
                        if not (x >> (p-1)) & 1:
                            x_minus[word] += weight
                    assert sum(x_all) == 2*sum(x_minus)
                    for a in range(p):
                        required = (1 << p)-(1 << a)
                        b = [0]*(1 << j)
                        for (x, zeros), weight in bridges(j).items():
                            if zeros & required:
                                b[x] += weight
                        assert dominates(x_minus, b), (p, u, j, start, a)
                        checks += 1
                        nx, nb = sum(x_all), sum(b)
                        for w, (f, g) in enumerate(zip(x_all, b)):
                            assert g > 0
                            assert f*nb <= K_SIDE[j-p, u-p]*g*nx, (p, u, j, start, a, w)
                            assert f*b[-1] <= g*x_all[-1], (p, u, j, start, a, w)
                            words += 1
                            if f*nb*largest.denominator > g*nx*largest.numerator:
                                largest, witness = F(f*nb, g*nx), (p, u, j, start, a, w)
    print(f"Ordered bridge comparisons: {checks}; individual words: {words}.")
    print(f"Largest observed density ratio: {largest} at {witness}.")


def cells():
    tests = 0
    for p in range(2, 6):
        for r in range(2, 6):
            m = p+r+2
            patterns = []
            for bits in range(1 << (m-1)):
                t = [0]+[k for k in range(1, m) if bits >> (k-1) & 1]+[m]
                internal = [k for k in t if p <= k <= p+2]
                cell = (internal[0], internal[-1]) if internal else None
                count = prod(2*catalan(b-a-1) for a, b in zip(t, t[1:]))
                left = max(k for k in t if k < p)
                right = m-min(k for k in t if k > p+2)
                patterns.append((cell, left, right, count))
            assert sum(w for _, _, _, w in patterns) == central(m)
            for i in range(p+1):
                for h in range(r+1):
                    counts = Counter()
                    for cell, left, right, w in patterns:
                        a, b = i > left, h > right
                        counts[cell, a, b] += w

                    def table(key):
                        return [counts[key, a, b] for a in range(2) for b in range(2)]

                    o = table(None)
                    for u in range(p, p+3):
                        for v in range(u, p+3):
                            z = table((u, v))
                            assert sum(z) and sum(o)
                            assert z[0]*z[3] == z[1]*z[2]
                            assert o[0]*sum(z) <= z[0]*sum(o)
                            tests += 1
    print(f"Cell independence and common-excursion activity comparisons: {tests}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    numerical_bounds()
    order_and_density()
    cells()
    print("PASS")
