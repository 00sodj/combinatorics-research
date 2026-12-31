"""Exact finite checks of mixed-summation.tex. Needs check_local_defect.py."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from check_local_defect import a, c, first, paths, R, total

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


@lru_cache(None)
def prefix(i,p,v):
    return sum(c(i,u)*a(v-u) for u in range(i,p))


def check_raw():
    tests = 0
    for m in range(2,9):
        zeros = Counter()
        for (_,z),n in paths(m).items():
            zeros[z] += n
        for p in range(1,m):
            for i in range(p):
                for h in range(1,m-p+1):
                    hist = Counter()
                    for z,n in zeros.items():
                        v = (z & first(m-h+1)).bit_length()-1
                        hist[R(z,i),v] += n
                    for v in range(p,m-h+1):
                        val = sum(hist[u,v] for u in range(i,p))
                        assert Q(val,total(m)) == prefix(i,p,v)*c(h,m-v)/a(m)
                        tests += 1
                    for k in range(1,(m-h+1-p)//2+1):
                        S = sum(n for (u,v),n in hist.items() if p<=u<p+k<=v)
                        L = sum(c(i,u) for u in range(p,p+k))
                        assert Q(2*S,total(m)) >= L
    print("Boundary comparisons by direct walk counts:",tests)


def scales(n):
    return [1 << j for j in range(n.bit_length())]


def coeff(m,p,q,i,J):
    h = m-p-J+1
    D = p-i
    pure, mixed, short = [Q(0)], [Q(0)], [Q(0)]
    for v in range(p,q):
        factor = c(h,m-v)/a(m)
        pure.append(pure[-1]+a(v)*factor)
        mixed.append(mixed[-1]+prefix(i,p,v)*factor)
        short.append(short[-1]+c(i,v))
    K = Q(h,m)*a(h)/a(m)
    masses = [Q(0) for s in scales(min(p,q-p))]
    for d in scales(q-p):
        e = min(d,J)
        length = min(q-p,2*d-1)
        P, Ps = pure[length], mixed[length]
        # Exact signed-free squared ratios in (2).
        r2 = (P/(K*e))**2 * J*(p+e)
        s2 = (Ps/(K*e))**2 * J*p*(D+e)/D
        assert Q(1,1024) <= min(r2,s2) <= max(r2,s2) <= 1024
        # Upper bound the root W by an integer, avoiding all rounding errors.
        W = 1 + isqrt((p+e)//e)
        for k,cc in enumerate(scales(min(p,q-p))):
            cap = e if 2*cc>D else min(e,2*cc-1)
            masses[k] += Ps*W*short[cap]
        if d>=J:
            break  # All later terms have exactly the same e and probabilities.
    for k,cc in enumerate(scales(min(p,q-p))):
        bound = short[cc]/2 if 2*cc<=J else mixed[cc]
        assert masses[k] <= 256*bound
    return len(masses)


def main():
    check_raw()
    cases = tests = 0
    for ell in (2,4,12,32):
        m,q = 40*ell,3*ell
        for p in sorted(set([1,2,ell,2*ell,q-1])):
            for i in sorted(set([0,1,p//2,p-1])):
                if i>=p:
                    continue
                for J in sorted(set([1,2,3,ell,2*ell,m-p])):
                    tests += coeff(m,p,q,i,J)
                    cases += 1
    print("Parameter cases:",cases,"exact scale coefficients checked:",tests)
    print("PASS. Finite bounds are only sanity checks of the uniform proof.")


if __name__ == "__main__":
    main()
