"""Exact checks for short-interval.tex. Standard Python 3, with assertions."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb

if not __debug__:
    raise SystemExit("Enable assertions.")

stats = Counter()


@lru_cache(None)
def B(n):
    return comb(2*n, n)


@lru_cache(None)
def cut(i, u):
    """Count length-2u walks ending at the first zero at or after 2i."""
    if i == 0:
        return int(u == 0)
    if u < i:
        return 0
    num, rem = divmod(B(i)*B(u-i)*i, u)
    assert rem == 0
    return num


def enumerate_boundaries(m):
    """Compare two-boundary counts with direct enumeration of every short walk."""
    by_pair = Counter()
    for ups in combinations(range(1,2*m+1), m):
        z = 0
        zeros = [0]
        for s in range(1,2*m+1):
            z += 1 if s in ups else -1
            if z == 0:
                zeros.append(s//2)
        for i in range(1,m):
            u = next(t for t in zeros if t >= i)
            for h in range(1,m):
                v = next(t for t in reversed(zeros) if t <= m-h)
                by_pair[i,h,u,v] += 1
    for i in range(1,m):
        for h in range(1,m):
            for u in range(i,m-h+1):
                for v in range(u,m-h+1):
                    val = cut(i,u)*B(v-u)*cut(h,m-v)
                    assert by_pair[i,h,u,v] == val
                    stats["short boundary identities"] += 1


def check(m, ell, p, q, d, i, j):
    h = m-j+1
    N = min(q-1,p+2*d-2)
    e = min(d,j-p)
    A, D = min(p,e), p-i
    assert 1 <= i < p < q <= 3*ell and m >= 40*ell
    assert p < j <= m and 1 <= d <= q-p and e >= 64
    # P and star below are counts over a common denominator B(m).
    P = star = first = 0
    for v in range(p,min(j,N+1)):
        tail = cut(h,m-v)
        P += B(v)*tail
        weight = sum(cut(i,u)*B(v-u) for u in range(i,p))*tail
        star += weight
        if v <= p+e//16:
            first += weight
    assert 0 < star <= P <= B(m)
    assert (p+e)*P**2 <= 4*e*B(m)**2
    assert A*star**2 <= 25*D*P**2
    assert 4*A*(p+e)*star**2 <= 25*D*e*B(m)**2
    assert first*70 >= star
    stats["long intervals"] += 1
    # We evaluate the right event by subtracting the short initial part in V.
    def right(c):
        return sum(cut(i,u)*(B(m-u) - sum(B(v-u)*cut(h,m-v)
                                          for v in range(u,p+c)))
                   for u in range(p,p+c))
    K = e//16
    scale = 4**(p+K-1)
    free = [cut(i,p+x)*4**(K-1-x) for x in range(K)]
    for n in range(1,K+1):
        c = min(n,D)
        target = right(c)
        assert 2*target*scale >= sum(free[:c])*B(m)
        assert (star*sum(free[:n]))**2*(p+e) <= (80*target*scale)**2*e
        stats["prefix estimates"] += 1
        grouped = sum(free[x] for x in range(K) if n <= min(x+1,D) < 2*n)
        if grouped:
            assert (star*grouped)**2*(p+e) <= (160*right(n)*scale)**2*e
            stats["group estimates"] += 1


if __name__ == "__main__":
    for n in range(2,8):
        enumerate_boundaries(n)
    for ell,p in ((22,2),(32,15),(64,64),(96,200),(128,96)):
        m,q = 40*ell,3*ell
        gap = q-p
        for d in sorted({64,(gap+64)//2,gap}):
            for i in sorted({1,p//2,max(1,p-3),p-1}):
                for j in sorted({p+64,p+d,p+2*d,m//2,m}):
                    check(m,ell,p,q,d,i,j)
    print(dict(stats))
    print("All exact checks passed.")
