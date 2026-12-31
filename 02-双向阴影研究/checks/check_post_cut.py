"""Two exact counts for the failure of the conditional stochastic order.

Run python -I -B -S check_post_cut.py with assertions enabled.
"""
from functools import lru_cache
from math import comb

if not __debug__:
    raise SystemExit("Enable assertions.")


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


@lru_cache(None)
def central(j):
    return comb(2*j, j)


@lru_cache(None)
def catalan(j):
    return central(j)//(j+1)


def prefix(i, j):
    return catalan(j-1)+sum((central(u)//2)*catalan(j-u-1) for u in range(1, i))


def formula(s, i, k, d):
    U = sum(choose(2*i-1, i-1-j)*choose(2*(s-i), s-i-k-j) for j in range(i))
    V = U-sum(prefix(i, j)*choose(2*(s-j), s-j-k) for j in range(i+1, i+d+1))
    L = central(s)//2
    W = sum(prefix(i+1, j)*central(s-j) for j in range(i+d+1, s+1))
    return V, U, W, L


def direct(s, i, k, d):
    """Two signed walks with odd-time tests. No first-negative formula used."""
    z = 2*k-1
    high, low = {(0, False): 1}, {0: 1}
    for t in range(1, 2*s):
        front, back = {}, {}
        steps = 2*s-1-t
        for (h, returned), n in high.items():
            for y in (h-1, h+1):
                if t % 2 and 2*i-1 <= t < 2*(i+d) and y < 0:
                    continue
                if abs(y-z) > steps:
                    continue
                key = y, returned or (y == 0 and t >= 2*i)
                front[key] = front.get(key, 0)+n
        for h, n in low.items():
            for y in (h-1, h+1):
                if t % 2 and 2*i < t < 2*(i+d) and y < 0:
                    continue
                if abs(y+1) > steps:
                    continue
                back[y] = back.get(y, 0)+n
        high, low = front, back
    return high.get((z, True), 0), low.get(-1, 0)


def verify(s, i, k, d):
    v, u, w, l = formula(s, i, k, d)
    assert direct(s, i, k, d) == (v, w)
    assert direct(s, i, k, 0) == (u, l)
    return v, u, w, l


if __name__ == "__main__":
    count = 0
    for s in range(3, 11):
        for i in range(1, s-1):
            for k in range(1, s-i+1):
                for d in range(1, s-i):
                    v, u, w, l = verify(s, i, k, d)
                    assert u > 0 and v*l >= w*u
                    count += 1
    print("small formula checks", count)
    for s, i, k, d in ((440, 176, 22, 102), (512, 192, 28, 110),
                        (640, 320, 32, 100), (440, 170, 20, 125),
                        (500, 200, 22, 125), (600, 240, 24, 160)):
        v, u, w, l = verify(s, i, k, d)
        assert 0 < v*l < w*u
        M = choose(2*s-1, s-k)
        passes = i in (176, 192, 320)
        assert (v*(M+2*u) >= 2*u*u) == passes
        print("s i z d", s, i, 2*k-1, d,
              "floors x 1e9", 10**9*v//u, 10**9*w//l,
              "cap x 1e9", 10**9*(2*u)//(M+2*u))
    print("PASS")
