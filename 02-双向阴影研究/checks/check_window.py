"""Integer and rational checks for balanced-window.tex. Python 3.10+.

The theorem is proved analytically. This program cross-checks the exact
two-test criterion on short bridges and the moment identities on a wider
range of integers. It uses no floating point calculations.
"""
from fractions import Fraction as Q
from math import comb
from functools import lru_cache
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O.")


@lru_cache(maxsize=100000)
def K(n, z):
    """Unnormalized walk count. All common powers of 2 cancel."""
    return 0 if abs(z) > n or (z+n) % 2 else comb(n, (n+z)//2)


@lru_cache(maxsize=100000)
def positive(a, L, k):
    return sum(K(a, z-2*k)*(z+1)*K(L, z+1) for z in range(1, L, 2))


@lru_cache(maxsize=100000)
def coord(n, s, k, l):
    return sum(K(s, z-2*k)*K(n-s, z-2*l) for z in range(1, 2*n, 2))


def axis(n, a, b):
    L = b-a
    return (positive(a, L, 1)*coord(n, b, 0, 0)
            <= positive(a, L, 0)*coord(n, b, 1, 0))


def criterion(n, a, b):
    return axis(n, a, b) and axis(n, n-b, n-a)


def identities(a, L, T):
    A, N, n = a+1, a+L+1, a+L+T
    B = T+1
    weights = [K(a, z)*(z+1)*K(L, z+1) for z in range(1, L, 2)]
    mu = Q(sum((2*i+1)*w for i, w in enumerate(weights)), sum(weights))
    U = Q(A*L*K(A, 0)*K(L, 0), N*K(N, 0))
    V = Q(A*L, N-1)
    R = V/U
    diff = Q(A-L-2, N-2)
    assert mu == (Q(a, A)*R-diff)/(1+R/A)
    nu_weights = [K(a, z)*sum(K(L, y-z)*K(T, y)
                              for y in range(1, T+1, 2))
                  for z in range(-a, a+1, 2)]
    nu = Q(sum((2*i-a)*w for i, w in enumerate(nu_weights)), sum(nu_weights))
    assert nu == Q(a*N*B*K(N, 0)*K(B, 0), (N-1)*4*n*K(n, 0))
    if min(a,T)>L:
        assert mu*mu*(L+1) <= (Q(a,A)*R)**2*L
        if n*L*355**2 <= 4*a*T*113**2:  # 355/113 > pi
            assert mu <= nu
            assert criterion(n, a, n-T)


def words(n, a, b, k, l):
    """Count full words by direct dynamic programming."""
    row = {(2*k, 0): 1}
    for t in range(1, n+1):
        nxt = {}
        for (height, word), count in row.items():
            for z in (height-1, height+1):
                if abs(z-2*l) > n-t:
                    continue
                v = word
                if a <= t <= b and t % 2 and z > 0:
                    v |= 1 << ((t-a)//2)
                nxt[z, v] = nxt.get((z,v), 0) + count
        row = nxt
    return [row.get((2*l, word), 0) for word in range(1 << ((b-a)//2+1))]


def brute(n, a, b):
    low = words(n, a, b, 0, 0)
    assert all(low)
    for k,l in product(range(n//2+1), repeat=2):
        raised = words(n, a, b, k, l)
        smallest = min(coord(n, s, k, l) for s in range(a, b+1, 2))
        if any(w*coord(n, b, 0, 0) > u*smallest
               for u, w in zip(low[1:-1], raised[1:-1])):
            return False
    return True


def factored(n, a, b):
    L = b-a
    x0 = coord(n,b,0,0)
    return all(positive(s, L, k)*x0 <= positive(s,L,0)*coord(n,s+L,k,0)
               for s in (a,n-b) for k in range(n//2+1))


if __name__ == "__main__":
    windows = passed = direct = 0
    for n in range(4, 64, 2):
        for a in range(1,n-2,2):
            for b in range(a+2,n,2):
                ok = criterion(n,a,b)
                identities(a,b-a,n-b)
                assert ok == factored(n,a,b)
                windows += 1
                passed += ok
                if n <= 20:
                    assert ok == brute(n, a, b)
                    direct += 1
    print("Windows tested:", windows, "passing both tests:", passed)
    print("Full sign-word enumeration:", direct, "windows")
    for n,a,b in ((30,13,17),(60,25,35),(100,41,59),(100,45,55),
                  (200,85,115),(500,211,289),(500,205,295)):
        identities(a,b-a,n-b)
        print((n,a,b), "ratio", Q(n*(b-a),a*(n-b)),
              "passes", criterion(n,a,b))
    print("All exact checks passed.")
