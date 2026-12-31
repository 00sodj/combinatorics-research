"""Exact arithmetic checks for the quantitative supplement. Requires Python 3.9+."""
from math import comb, perm


def row(n):
    values = {0: 1}
    for i in range(1, n + 1):
        values[i] = values[i - 1] * (n + 1 - i) // i
    return lambda i: values.get(i, 0)


def off():
    count = 0
    for k in range(2, 9):
        n0 = 12 * k * k
        for n in [*range(64), n0 - 1, n0, n0 + 1, n0 + 3]:
            b = row(n)
            for s in range(-k, n // 2 + 1):
                z = n + 1 - s
                for d in range(4):
                    for e in range(4):
                        g1 = d * (b(s)-b(s+k)) - e * (b(z-1)-b(z-1+k))
                        g2 = e * (b(z)-b(z+k)) - d * (b(s-1)-b(s-1+k))
                        l1 = (d+e) * b(s)
                        l2 = (d+e) * b(s-1)
                        if s <= 0 or g2 >= 0:
                            assert g2 >= 0 and l2 <= d*b(s)+e*b(z)
                        else:
                            assert g1 >= 0 and l1 <= 2*d*b(s)
                        if n >= n0:
                            assert max(g1*(n+1)-l1, g2*(n+1)-l2) >= 0
                        count += 1
    return count


def central():
    count = 0
    for k in range(2, 9):
        for t in range(2, 25):
            D = (t-1) * (k-1)
            for i in sorted(set([D//2+1, D, D+1, 2*D+3, 20*D*k*k, 10**9])):
                h0 = max(6*k*k, 3*k*k*(D+1)-i)
                for h in [h0, h0+1, 2*h0, 10**12]:
                    # Ratios B[h+k]/B[h] and B[h+k+1]/B[h], common denominator scale.
                    scale = perm(h+k+1, k+1)
                    bk = perm(h+1, k) * (h+k+1)
                    bk1 = perm(h+1, k+1)
                    u = scale - bk
                    d = bk - bk1
                    assert d * (h+1)**2 >= 2*k*scale*(h+1-k*k)
                    assert u * (h+1) <= k*(k-1)*scale
                    assert (i*d-(t-1)*u)*t*(2*h+2) >= (2*i+t-1)*scale
                    count += 1
    return count


def threshold():
    count = 0
    for k in range(2, 8):
        for t in range(2, 12):
            for r in range(k+1, 32):
                n, q = 2*r+t+1, r+t
                for i in range(r+1):
                    m, h = t+2*i, r-i
                    b = row(n-m)
                    score = sum(comb(m, a) * (b(q-a) - b(q-a+k))
                                for a in range(t+i, m+1))
                    if i:
                        u = b(h) - b(h+k)
                        v = b(h) - b(h+1+k)
                        assert (score-old)*(m-1) == comb(m-1, i)*((i+t-1)*u-i*v)
                        if 2*i <= (t-1)*(k-1):
                            assert score > old
                    else:
                        assert score > 0
                    old = score
                    count += 1
    return count


def capacity():
    count = 0
    for k in range(2, 12):
        for t in range(2, 15):
            d = (t-1)*(k-1)
            m = t+2*(d//2)
            B = 2*m+t+k
            for r in [4*B*B, 288*t*t*k**3*(t+k-1)*2**B]:
                num = perm(r+1,m)*perm(r+t,m+t+k)
                den = perm(2*r+t+1,B)
                assert num * 2**(B+1) >= den
                assert (r+1)**k < 2*(r+1-m)**k
                if r == 4*B*B and B < 25:
                    J = r+1-m
                    assert num*comb(2*r+t+1,r+t) == den*comb(2*J-k-1,J)
                count += 1
    return count


if __name__ == '__main__':
    for test in (off, central, threshold, capacity):
        print(f'{test.__name__}: {test():,} exact checks passed.')

