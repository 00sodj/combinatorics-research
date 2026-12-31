"""Integer flow certificates for one block on monotone intersecting sign rules.

Run python -I -B -S check_sign_flows.py or specify the first and last rank.
No optimization library is used. A lower bound is accepted only via a direct
integer inequality or a feasible flow with the required value. Each flow is
verified against the defining network before its bound is used.
"""
from array import array
from functools import lru_cache
from itertools import product
from math import comb
from time import perf_counter
import sys


def binom(n, k):
    return comb(n, k) if 0 <= k <= n else 0


@lru_cache(None)
def runs(d):
    """Endpoint positive run lengths and product of internal Catalan counts."""
    catalan = [comb(2*i, i)//(i+1) for i in range(d+1)]
    out = []
    for z in range((1 << d)-1):
        # Every word considered here has a zero. Its two positive end runs
        # are disjoint and may be empty.
        a = ((z+1) & -(z+1)).bit_length()-1
        b = d-(((1 << d)-1) ^ z).bit_length()
        start = a
        factor = 1
        for i in range(a+1, d-b):
            if ((z >> i) ^ (z >> (i-1))) & 1:
                factor *= catalan[i-start]
                start = i
        out.append((a, b, factor*catalan[d-b-start]))
    return out


@lru_cache(None)
def row(m, k, l):
    """Counts by residual word after deleting k initial and l final forced bits."""
    d = m-k-l
    assert d > 0
    def ballots(j):
        return [comb(2*(i+j), i)-binom(2*(i+j), i-1) for i in range(d+1)]
    L, R = ballots(k), ballots(l)
    tally = [L[a]*R[b]*u for a, b, u in runs(d)]
    total = comb(2*m, m-k+l)
    tally.append(total-binom(2*m, m-k-l-1))
    assert sum(tally) == total
    return tally


def block(m, k, l, s):
    return comb(2*m, m-k+l)-sum(
        binom(2*s-1, u)*binom(2*m-2*s+1, m-k+l-u)
        for u in range(max(0, s-k)))


def cross_check(m):
    """Independent walk recursion for small ranks, including every block count."""
    for k in range(m):
        for l in range(m-k):
            data = {(2*k, 0): 1}
            for t in range(1, 2*m+1):
                other = {}
                for (h, x), v in data.items():
                    for z in (h-1, h+1):
                        key = z, (x | (1 << (t//2)) if t % 2 and z > 0 else x)
                        other[key] = other.get(key, 0) + v
                data = other
            full = [data.get((2*l, x), 0) for x in range(1 << m)]
            mask = ((1 << k)-1) | ((1 << m)-(1 << (m-l)))
            expected = row(m, k, l)
            assert sum(full) == sum(expected)
            for x, v in enumerate(expected):
                assert full[mask | (x << k)] == v
            for s in range(1, m+1):
                assert sum(t for x, t in enumerate(full) if x >> (s-1) & 1) == block(m,k,l,s)


def statuses(m, p, q):
    """+1 forced accepted, -1 forced rejected, 0 free."""
    suffix = (1 << m) - (1 << (p-1))
    prefix = (1 << q) - 1
    next_suffix = (1 << m) - (1 << p)
    prev_prefix = (1 << (q-1)) - 1
    ans = []
    for x in range(1 << m):
        yes = x & suffix == suffix or x & prefix == prefix
        no = x & next_suffix == x or x & prev_prefix == x
        assert not (yes and no)
        ans.append(int(yes)-int(no))
    assert all(ans[-1-x] == -1 for x, st in enumerate(ans) if st == 1)
    return ans


class Projections:
    def __init__(self, m, p, q):
        self.m, self.p, self.q = m, p, q
        self.N = comb(2*m, m)
        self.base = row(m, 0, 0)
        self.st = statuses(m, p, q)
        single = [a if st >= 0 else 0 for a, st in zip(self.base, self.st)]
        both = [a if st >= 0 else 0 for a, st in zip(single, reversed(self.st))]
        self.tables = {(0, 0): (self.st, single, both)}

    def get(self, k, l):
        if (k, l) not in self.tables:
            # Sum base masses over the deleted bit. Set that bit to one
            # when retrieving statuses of the lifted words.
            if k:
                st, a, b = self.get(k-1, l)
                new = st[1::2]
                def merge(v):
                    return [x+y for x, y in zip(v[::2], v[1::2])]
            else:
                st, a, b = self.get(k, l-1)
                n = len(st)//2
                new = st[n:]
                def merge(v):
                    return [x+y for x, y in zip(v[:n], v[n:])]
            self.tables[k, l] = new, merge(a), merge(b)
        return self.tables[k, l]

    def single(self, s, k, l):
        st, a, b = self.get(k, l)
        h = block(self.m, k, l, s)
        c = [self.N//2*t - h*u for t, u in zip(row(self.m, k, l), a)]
        weight = [h*u for u in b]
        return lower_bound(st, c, weight)

    def joint(self, s, t, left, right, alpha=1, beta=1):
        """Use a common unprojected table for two (possibly different) rows."""
        m = self.m
        h = alpha*block(m, *left, s)+beta*block(m, *right, t)
        c = [-h*x for x in self.base]
        for a, (k, l) in [(alpha, left), (beta, right)]:
            mask = ((1 << k)-1) | ((1 << m)-(1 << (m-l)))
            for z, v in enumerate(row(m, k, l)):
                c[mask | (z << k)] += (self.N//2)*a*v
        return lower_bound(self.st, c, None)

def lower_bound(st, c, weight):
    """Prove nonnegativity on all admissible truth tables, or return False."""
    n = len(st)
    d = n.bit_length()-1
    assert n == 1 << d and len(c) == n
    if weight is not None:
        assert weight == weight[::-1] and min(weight) >= 0
    fixed = sum(x for x, s in zip(c, st) if s > 0)
    free = [z for z, s in enumerate(st) if not s]
    if weight is not None:
        for z in range(n):
            if st[z] > 0:
                w = n-1-z
                if st[w] > 0 and z < w:
                    fixed += weight[z]
                elif st[w] == 0:
                    c[w] += weight[z]
    # Independent complementary pairs often suffice without flow.
    total = fixed
    for z in free:
        w = n-1-z
        if st[w]:
            total += min(0, c[z])
        elif z < w:
            total += min(0, c[z], c[w],
                         c[z]+c[w]+weight[z] if weight is not None else 0)
    if total >= 0:
        stats["direct"] += 1
        return True

    target = 2*(-fixed - sum(min(0, c[z]) for z in free))
    source, sink = 2*n, 2*n+1
    assert target > 0

    def arcs():
        for z in free:
            v = c[z]
            if v > 0:
                yield z, sink, v
                yield source, n+z, v
            elif v < 0:
                yield source, z, -v
                yield n+z, sink, -v
            if st[-z-1] == 0:
                cap = target if weight is None else weight[z]
                if cap:
                    yield z, 2*n-1-z, cap
            bits = n-1-z
            while bits:
                bit = bits & -bits
                y = z | bit
                if not st[y]:
                    yield z, y, target
                    yield n+y, n+z, target
                bits -= bit

    stats["flows"] += 1
    return prove_flow(arcs, source, sink, target)


def prove_flow(arcs, source, sink, target):
    """Construct a feasible flow and independently check every arc and balance."""
    vertices = sink+1
    if vertices >= 32768:
        graph = [array('I') for _ in range(vertices)]
        to = array('I')
    else:
        graph = [[] for _ in range(vertices)]
        to = []
    cap = []
    for x, y, c in arcs():
        e = len(cap)
        graph[x].append(e)
        graph[y].append(e+1)
        to.append(y)
        to.append(x)
        cap.append(c)
        cap.append(0)

    def push(x, value):
        if x == sink:
            return value
        neighbours = graph[x]
        j = index[x]
        level = depth[x]+1
        while j < len(neighbours):
            e = neighbours[j]
            if cap[e] and depth[to[e]] == level:
                f = push(to[e], min(value, cap[e]))
                if f:
                    index[x] = j
                    cap[e] -= f
                    cap[e ^ 1] += f
                    return f
            j += 1
        index[x] = j
        return 0

    needed = target
    while needed:
        depth = [-1]*vertices
        depth[source] = 0
        queue = [source]
        for x in queue:
            if depth[sink] >= 0:
                break
            layer = depth[x]+1
            for e in graph[x]:
                if cap[e]:
                    y = to[e]
                    if depth[y] < 0:
                        depth[y] = layer
                        queue.append(y)
        if depth[sink] < 0:
            return False
        index = [0]*vertices
        while needed:
            f = push(source, needed)
            if not f:
                break
            needed -= f

    # Certification uses a fresh listing of arcs, not the search state.
    bal = [0]*vertices
    bal[source] = target
    bal[sink] = -target
    e = 0
    for x, y, limit in arcs():
        flow = cap[e+1]
        assert 0 <= flow <= limit and cap[e]+flow == limit
        assert to[e] == y and to[e+1] == x
        bal[x] -= flow
        bal[y] += flow
        e += 2
    assert e == len(cap) and not any(bal)
    return True

def certify_pair(m, p, q):
    pivot = Projections(m, p, q)
    rows = [(k, l) for k in range(q) for l in range(m-p+1) if 0 < k+l < m]
    rows.sort(key=lambda t: (t[0]+t[1], min(t)))
    candidates = sorted(range(p, q+1), key=lambda s: abs((p+m+1-q)*s - m*p))
    unresolved = {}
    for s in candidates:
        # Run the shorter test first. A success already covers every listed row.
        bad = []
        for k, l in rows:
            if not pivot.single(s, k, l):
                bad.append((k, l))
        if not bad:
            return (s,), {}
        for t, other in unresolved.items():
            cert = {}
            for a, b in product(other, bad):
                if not pivot.joint(t, s, a, b):
                    break
                cert[t, s, a, b] = 1
            else:
                return (t, s), cert
        unresolved[s] = bad
    raise ArithmeticError((m, p, q, unresolved))


def rank(m):
    global stats
    stats = {"direct": 0, "flows": 0}
    start = perf_counter()
    row.cache_clear()
    runs.cache_clear()
    if m <= 6:
        cross_check(m)
    count = paired = 0
    for p in range(2, (m+1)//2+1):
        chosen = []
        for q in range(p+1, m+2-p):
            anchors, cert = certify_pair(m, p, q)
            count += 1
            if len(anchors) > 1:
                paired += 1
                print(f"  m={m}, p={p}, q={q} joint checks {list(cert)}", flush=True)
            chosen.append("/".join(map(str, anchors)))
        if chosen:
            print(f"  m={m} p={p} q={p+1}..{m+1-p}: " + " ".join(chosen),
                  f"   {perf_counter()-start:.1f}s", flush=True)
    print(f"PASS m={m} pivot pairs={count}, two choices={paired}, "
          f"direct={stats['direct']}, flow attempts={stats['flows']}, "
          f"time={perf_counter()-start:.2f}s", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    first = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    last = int(sys.argv[2]) if len(sys.argv) > 2 else 16
    assert 1 <= first <= last
    for m in range(first, last+1):
        rank(m)
