"""Rational checks for fixed-improved.tex. Standard Python 3.10+, no -O."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

if not __debug__:
    raise SystemExit("Enable assertions.")

beta = Q(1, 2000)
eta = Q(1, 8192)
delta = Q(1, 20)


def constants():
    c = lambda e: (1+beta)*(1+(1+beta)*e)/(2*(1-beta))
    assert Q(38,39)**2/(2*(1+beta)) > Q(47,100)
    assert c(Q(53,100)) < Q(77,100) and c(Q(1,10)) < Q(56,100)
    assert Q(17,2)/Q(23,100)-1 <= 36
    assert 10*Q(44,100) >= Q(7,2)
    assert 4*Q(56,100)/Q(45,100)+Q(56,100) <= Q(554,100)
    assert 2+(3*Q(554,100)-1)/Q(44,100) <= 38
    assert delta*38 < 2
    assert 4*eta <= beta and eta <= Q(1,8)
    assert (1+eta**2)**2*(1-eta**2) >= 1
    assert (1+2*eta)**2 <= (1+10*eta)*(1-2*eta)
    assert (1-2*eta)**2 >= (1-10*eta)*(1+2*eta)
    assert (1+10*eta)**10 <= (1+150*eta)*(1-4*eta)**4
    assert (1-10*eta)**10 >= (1-150*eta)*(1+4*eta)**4
    assert Q(1,12)-eta >= Q(1,13) and Q(1,144)-2*eta >= Q(1,150)
    assert 78+1350*eta <= 100 and 400*eta < delta



def sharper_constants():
    beta2, eta2, delta2 = Q(1,400), Q(1,512), Q(1,10)
    assert Q(18,19)**2/(2*(1+beta2)) > Q(44,100)
    assert (1+beta2)**2/(2*(1-beta2)) < Q(504,1000)
    for e in (Q(1,10), Q(56,100)):
        assert Q(1,2)+Q(7,2)*e <= 21*e*(Q(496,1000)-Q(504,1000)*e)
    assert Q(504,1000)*Q(11,10) <= Q(56,100)
    assert 2*Q(56,100)/Q(45,100) < Q(249,100)
    assert 2+Q(647,44) <= 17 and 20*delta2 <= 2
    C = Q(101,100)
    a = C*eta2
    assert (1+2*a)/(1-a) <= C
    assert C*C*eta2 <= Q(103,100)*eta2 <= beta2
    assert C*(3+a)/(1-a) < Q(31,10)
    assert (1+Q(31,10)*eta2)**4 <= (1+18*eta2)*(1-Q(103,100)*eta2)**4
    assert (1-Q(31,10)*eta2)**4 >= (1-18*eta2)*(1+Q(103,100)*eta2)**4
    assert Q(1,3)-eta2 >= Q(10,31) and Q(1,9)-2*eta2 >= Q(1,10)
    assert 2*(2+Q(31,10))+90*eta2 <= 11 and 47*eta2 < delta2

    # Check against the full hypergeometric distribution, including n=2.
    from math import comb
    checks = 0
    for n in range(2,102,2):
        m = n//2
        for s in range(1,n):
            b = s*(n-s)
            p4 = Q(sum((2*u-s)**4*comb(s,u)*comb(n-s,m-u)
                       for u in range(max(0,s-m),min(s,m)+1)), comb(n,m))
            assert p4 == (Q(b*(3*b-2*n), (n-1)*(n-3)) if n >= 4 else 1)
            assert p4 <= 3*Q(b,n-1)**2
            checks += 1
    print("Fourth moments checked:", checks)


@lru_cache(None)
def monotone(r):
    if not r:
        return [(0,), (1,)]
    return [a+b for a in monotone(r-1) for b in monotone(r-1)
            if all(s <= t for s,t in zip(a,b))]


def laws(r, tolerance):
    size = 1 << r
    yield [1]*size
    if r >= 2:
        # A parity perturbation with an even number of bits, attaining
        # the allowed beta across any split that cuts the parity support.
        mask = size-1-(r % 2)
        for sign in (1,-1):
            yield [tolerance+sign*(-1)**((w & mask).bit_count()) for w in range(size)]
    half = [10000+((17*w*w+11*w+1) % 3)-1 for w in range(size//2)]
    yield half+half[::-1]


def test_law(r, mu, tolerance, scale):
    size, total = 1 << r, sum(mu)
    assert mu == mu[::-1]
    # The atomwise test implies (1) for every pair of events by summation.
    for j in range(1,r):
        n = 1 << j
        for w, mass in enumerate(mu):
            product_count = sum(mu[w%n::n])*sum(mu[w//n*n : (w//n+1)*n])
            assert tolerance*abs(mass*total-product_count) <= product_count
    count = 0
    for f in monotone(r):
        if not f[-1] or any(x and y for x,y in zip(f, reversed(f))):
            continue
        p = sum(a*b for a,b in zip(f,mu))
        M, e = 2*p, total-2*p
        # All requirements and weights below use units 1/(scale*total).
        H = [0]
        rows = []
        for b in range(1,r+1):
            H.append(H[-1])
            for a in range(b):
                outside = (size-1) ^ ((1 << b)-(1 << a))
                F = sum(v*f[w | outside] for w,v in enumerate(mu))
                g, v = 2*(F-p), min(2*(F-p), e+total-F)
                need = scale*(M-g)+v
                H[b] = max(H[b], H[a]+need)
                rows.append((a,b,need))
        assert H[-1] == scale*M
        assert all(H[b]-H[a] >= need for a,b,need in rows)
        count += 1
    return count


if __name__ == "__main__":
    constants()
    sharper_constants()
    for tolerance, scale in ((2000, 20), (400, 10)):
        count = sum(test_law(r, mu, tolerance, scale)
                    for r in range(1,6) for mu in laws(r, tolerance))
        print("beta =", Q(1,tolerance), "law / family pairs checked:", count)
    print("All rational checks passed.")
