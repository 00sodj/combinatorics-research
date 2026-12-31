"""Exact checks for Changing one bias on the cube (Python 3.10+, stdlib).

Keep check_conditioning.py beside this script for the final flow tests.
All comparisons use integers or fractions. The Section 5 test covers
only Boolean functions in at most four dimensions. It cannot settle (2).
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import prod

if not __debug__:
    raise SystemExit("Enable Python assertions by removing -O.")


def mask(s):
    return sum(1 << (int(i)-1) for i in s)


def up(n, triples):
    seeds = [mask(s) for s in triples.split()]
    return tuple(int(any(x & e == e for e in seeds)) for x in range(1 << n))


@lru_cache(None)
def all_u(n):
    if not n:
        return ((0,), (1,))
    u = all_u(n-1)
    return tuple(a+b for a in u for b in u if all(x <= y for x,y in zip(a,b)))


def chi(x, t):
    return (-1) ** ((t & ~x).bit_count())


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def fair_cases(n=4):
    N = 1 << n
    tests = all_u(n)
    odd = [t for t in range(N) if t.bit_count() % 2]
    sig = {t: tuple(chi(x,t) for x in range(N)) for t in odd}
    duals = []
    for u in tests:
        gam = [dot(u,sig[1 << i]) for i in range(n)]
        duals.append([max(gam[i] for i in range(n) if t >> i & 1) for t in odd])
    for b in tests:
        a = tuple(y*(1-z) for y,z in zip(b,b[::-1]))
        assert all(not (x and y) for x,y in zip(a,b[::-1]))
        m = [2*dot(a,sig[t])**2 for t in odd]
        assert sum(m) == N*sum(a)
        for u,upper in zip(tests,duals):
            rhs = dot(m, upper)
            for c in (a,b):
                assert N*(N*dot(c,u) - sum(c)*sum(u)) >= rhs
    print(f"Section 2: {len(tests)} upper slices, {2*len(tests)**2} exact covariance tests.")


def product_weights(p):
    return tuple(prod(t if x >> i & 1 else 1-t for i,t in enumerate(p))
                 for x in range(1 << len(p)))


def faces(f, g, p):
    for s,w in enumerate(product_weights([2*t for t in p])):
        V = [x for x in range(len(f)) if x & s == x]
        G = {i: Q(2*sum(g[x] for x in V if x >> i & 1), len(V))
             for i in range(len(p)) if s >> i & 1}
        L = {t: 2*Q(sum(f[x]*chi(x,t) for x in V),len(V))**2
             for t in V if t.bit_count() % 2}
        assert sum(L.values()) == Q(sum(f[x] for x in V),len(V))
        yield s,w,L,G


def masks():
    p,r = Q(1,5), Q(2,7)
    f,g = up(4,"14 24 34"), up(4,"123")
    biases = [p,p,p,r]
    L = sum(w*m for s,w,c,G in faces(f,g,biases)
            for t,m in c.items() if not t & 8)
    assert L == r*Q(37,250)
    lhs = dot(product_weights(biases), [a*b for a,b in zip(f,g)])
    forced = L*p**2 + (dot(product_weights(biases),f)-L)*p**3
    assert lhs == r*p**3 < forced
    f = up(3,"13 23")
    g = [Q(3509,4491) if x&3 == 3 else -Q(99,499) if x&4 else -1
         for x in range(8)]
    assert all(g[x] <= g[y] for x in range(8) for y in range(8) if x&y == x)
    biases = [Q(9,20)]*3
    mu = product_weights(biases)
    assert all(sum(mu[x]*g[x] for x in range(8) if x >> i & 1)==0
               for i in range(3))
    best = sum(w*m*max(G[i] for i in G if t >> i & 1)
               for s,w,c,G in faces(f,g,biases) for t,m in c.items())
    actual = dot(mu,[a*b for a,b in zip(f,g)])
    assert best == -Q(1539,3992000) < 0 < Q(107811,3992000) == actual
    print(f"Section 3: two failed averaging rules. Best restricted bound {best}, actual {actual}.")

def obstruction():
    edges = "134 234 125 235 145 126 246 456".split()
    assert all(set(x) & set(y) for x,y in combinations(edges,2))
    # Mask, row multiplicity, selected coordinates for the two contained triples.
    rows = [
        ("1234", 1, {"134":"1", "234":"2"}),
        ("1235", 1, {"125":"15", "235":"23"}),
        ("1245", 2, {"125":"2", "145":"4"}),
        ("1345", 1, {"134":"34", "145":"15"}),
        ("2345", 1, {"234":"4", "235":"5"}),
        ("1246", 1, {"126":"1", "246":"4"}),
        ("2346", 1, {"234":"3", "246":"6"}),
        ("1256", 1, {"125":"15", "126":"26"}),
        ("1456", 1, {"145":"15", "456":"46"}),
        ("2456", 1, {"246":"2", "456":"5"}),
    ]
    terms = Counter()
    upper = 0
    for S,w,d in rows:
        assert set(d) == {e for e in edges if set(e)<=set(S)}
        a,b = d.keys()
        coords = "".join(d.values())
        assert len(coords)==len(set(coords))
        if set(coords)==set(S):
            upper += w*3
        else:
            assert set(coords)==set(a)^set(b)
            upper += w
        for e,selection in d.items():
            assert set(selection)<=set(e)
            for i in selection:
                terms[e,i] += w
    expected = {(e,i): 2 if e in ("125","145") else 1 for e in edges for i in e}
    assert terms == expected
    lower = 2*sum(terms[e,e[0]] for e in edges)
    assert lower == 20 > 19 == upper
    print(f"Section 4: monotone face weights would imply {lower}/16 <= {upper}/16.")


def tv(a,Y):
    """Return N times D_Y(a) by signed sums over projection fibres."""
    N = len(a)
    tmp = Counter()
    for x in range(N):
        tmp[x&Y] += a[x]-a[N-1-x]
    s = sum(abs(t) for t in tmp.values())
    assert s%2==0
    return s//2


def drops(a,order):
    Y = len(a)-1
    weights = []
    for i in order:
        Z = Y ^ (1 << i)
        weights.append(tv(a,Y)-tv(a,Z))
        Y = Z
    return weights


def small_tv(n=4):
    N = 1 << n
    tests = all_u(n)
    a,u = up(4,"12 23 134"), up(4,"4 13")
    w = drops(a, range(4))
    assert w == [2,2,2,1]
    G = [Q(2*sum(u[x] for x in range(16) if x >> i & 1),16) for i in range(4)]
    assert Q(dot(a,u),16)==Q(20,64) < Q(21,64)==dot(w,G)/16
    for u in tests:
        gamma = [sum(v*chi(x,1<<i) for x,v in enumerate(u)) for i in range(n)]
        order = sorted(range(n),key=lambda i:gamma[i])
        for a in tests:
            w = drops(a,order)
            assert N*dot(a,u)-sum(a)*sum(u) >= dot(w,[gamma[i] for i in order])
    print(f"Section 5: failed fixed order and {len(tests)**2} Boolean tests of (2) at n={n}.")


def slice_examples():
    # Six fair coordinates and either one or two exceptional coordinates.
    # The common weights are constant by symmetry of the three pairs.
    from check_conditioning import cut_or_flow, primitive
    a = tuple(int(z.bit_count() >= 5) for z in range(64))
    b = up(6,"12 34 56")
    c = tuple(1-x for x in b[::-1])
    d = tuple(1-x for x in a[::-1])
    assert list(map(sum,(a,b,c,d))) == [7,37,27,57]
    assert sum(x*y for x,y in zip(b,c)) == 19
    for f,p in ((a+b,[Q(4,5)]),(a+b+c+d,[Q(4,5),Q(7,11)])):
        assert all(not x or not y for x,y in zip(f,f[::-1]))
        assert all(f[x] <= f[x|1<<i] for x in range(len(f)) for i in range(6+len(p)))
        biases = [Q(1,2)]*6+p
        weights = [Q(7,64*6)]*6+[prob*gap/64 for prob,gap in zip(p,(30,20))]
        mu = product_weights(biases)
        assert sum(weights) == dot(mu,f)
        net = [mu[x]*(sum(w/r for i,(w,r) in enumerate(zip(weights,biases))
                            if x>>i & 1)-f[x]) for x in range(len(f))]
        assert cut_or_flow(primitive(net)) is None
    print("Sections 6 and 8: exact upward flows with one bias on seven bits and two on eight.")


if __name__ == "__main__":
    fair_cases()
    masks()
    obstruction()
    small_tv()
    slice_examples()
