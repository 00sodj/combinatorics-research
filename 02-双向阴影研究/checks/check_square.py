"""Exact tests of square-deficit.tex. Uses the adjacent check_deficit.py."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from check_deficit import walks, increasing, full_gap, scenarios

if not __debug__:
    raise SystemExit("Enable assertions.")
half = Q(1,2)


@lru_cache(None)
def low(m):
    return Counter(w for w,blocks,zeros in walks(m))


def threshold(m,p,q,L):
    return (m-q+1 >= L and 2*L*(2*(q-p)-1)*(m-p) <= (m-p+1)*(m-q+1))


def check(m, f, profiles):
    total = comb(2*m,m)
    full = (1 << m)-1
    p = max((w&-w).bit_length() for w in range(1 << m) if f[w])
    q = min(w.bit_length() for w in range(1 << m) if f[w])
    g = q-p
    D = (1 << (m-1))-sum(f)
    L = D.bit_length()
    assert 0 <= g <= L
    if not g:
        return (0,0,0)
    P,R = 1 << (p-1),1 << (q-1)
    first = (1 << p)-1
    tail = full ^ first
    # Conditional density of extendable negative prefixes at the split.
    b = Q(sum(n*f[w|tail] for w,n in low(p).items() if not w&P),comb(2*p,p))
    d = Q(2*sum(n for w,n in low(m).items() if w&P and not f[w|first]),total)
    gamma = Q(sum(n*f[w] for w,n in low(m).items()),total)
    assert 0 <= b <= half
    assert half-gamma >= (half-b)*d      # (5)
    good = m-q+1 >= L
    test = threshold(m,p,q,L)
    alpha = Q(L,m-p+1)
    cost = min(gamma,2*b*alpha)
    rhs = b*Q(m-q+1,(2*g-1)*(m-p))
    if test:
        assert cost <= rhs
    cuts=0
    for profile in profiles:
        activation = loss = plus_loss = overlap = initial = 0
        left = right = gainR = gainA = 0
        for (w,a),n in profile:
            gain = f[w|a]-f[w]
            assert gain >= 0
            if a & P:
                activation += n
                gainA += gain*n
                if not (a&R):
                    left += n
                if w&P:
                    initial += n*(not f[w|first])
                if not f[w|a]:
                    loss += n
                    if w&P:
                        plus_loss += n
                        if f[(full^w)|tail]:
                            overlap += n
            elif a&R:
                right += n
                gainR += gain*n
        assert 2*plus_loss == loss
        assert overlap <= b*loss         # (4) on F
        assert loss <= 2*initial <= d*activation     # (6)
        assert gainA >= half*activation - (half+b)*loss >= gamma*activation-2*b*loss
        assert gainR >= rhs*right        # (10)
        if good:
            assert loss <= alpha*left    # (8)
        if test:
            assert gainA+gainR >= gamma*activation+cost*(right-left)
            cuts+=1
    return (1,int(good),cuts)


def numerical():
    for L in range(3,301):
        m = 4*L*L
        for q in range(2,4*L+1):
            # The hardest product bound uses the largest allowable gap.
            g = min(q-1,L)
            p=q-g
            if q <= 2*L+1:
                assert m-q+1 >= 2*L*(2*g-1)
                assert threshold(m,p,q,L)
            else:
                assert Q(L,m-q+2)+Q(L,q) <= half
        assert m+1 >= 8*L
    print("Critical constants verified for 3 <= ell <= 300.")


def main():
    num = project = occ = weighted = 0
    for m in range(1,9):
        tests = increasing(m) if m <= 5 else (
           full_gap(m,p,q) for p in range(2,m-1)
           for q in range(p+1,m))
        profiles = scenarios(m,Counter(walks(m)))
        for f in tests:
            a,b,c = check(m,f,profiles)
            num += 1
            project += a
            occ += b
            weighted += c
    print("Rules:",num, "positive gaps:",project,"occupation tests:",occ,
          "weighted cuts:",weighted)
    assert weighted
    numerical()
    print("PASS")


if __name__ == "__main__":
    main()
