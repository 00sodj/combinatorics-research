"""Exact finite checks of both-axes.tex. Needs check_local_defect.py only."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from check_local_defect import a, c, first, low, paths, R, rules, total

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def prior_zero(z, y):
    return (z & first(y+1)).bit_length()-1


@lru_cache(None)
def direct(t, r, y, u):
    """Equation (10) via the free next return."""
    if u > y or u >= t:
        return Q(0)
    return a(u)*(c(1, r-u) + sum(c(1, w-u)*c(t-w, r-w)
                                   for w in range(y+1,t)))/c(t,r)


def check_split():
    count = 0
    for r in range(1,9):
        zeros = Counter()
        for (_, z), n in paths(r).items():
            zeros[z] += n
        for t in range(1,r+1):
            for y in range(r):
                law = Counter()
                for z, n in zeros.items():
                    if R(z,t)==r:
                        law[prior_zero(z,y)] += n
                for u in range(y+1):
                    assert Q(law[u],sum(law.values())) == direct(t,r,y,u)
                    count += 1
    print("Exact next-return split tests:", count)


def check_kernel():
    """A finite grid checks (9), including sources t<p and t near r."""
    count = 0
    peak = Q(0)
    for p,d in ((1,8),(4,8),(16,8),(2,16),(8,16),(32,16)):
        m = 1024
        n = p+2*d-2
        nu = {(t,r):c(t,r)*a(m-r)/a(m)
               for t in range(1,n+1) for r in range(p,n+1)}
        for e in (d//2,d):
            ys = range(p+e//4,p+e//2+1)
            for t in sorted({1,p,p+d//2,p+d-1,n}):
                weight = sum(nu[t,r] for r in range(p,n+1))
                T = max(t,p)
                for u in range(p+e//2+1):
                    W = sum(nu[t,r]*sum(direct(T,r,y,u) for y in ys)
                            for r in range(max(p+d-1,T),n+1))/(weight*len(ys))
                    ratio2 = (W*e/a(u))**2/(p+e)
                    peak = max(peak,ratio2)
                    assert ratio2 <= 64
                    count += 1
    print("Exact averaged-law tests:",count,
          "finite-grid peak ratio squared below", 1+int(peak))


def check_rule(m,f):
    p = max((s & -s).bit_length() for s in range(1 << m) if f[s])
    q = min(s.bit_length() for s in range(1 << m) if f[s])
    ell = ((1 << (m-1))-sum(f)).bit_length()
    if p >= q or m-q+1 < ell:
        return (0,0)
    full = first(m)
    gamma = Q(sum(f[s]*n for s,n in low(m).items()),total(m))
    alpha = Q(ell,m-p+1)
    b, B, H, nu = {}, Counter(), {}, {}
    for i in range(1,m+1):
        for r in range(p,q):
            nu[i,r] = c(i,r)*a(m-r)/a(m)
    for r in range(1,p):
        H[r] = Q(sum(n*f[first(r)|(s << r)] for s,n in low(m-r).items()),total(m-r))
    early = min(s for s in range(1,p+1)
                if all(H[r]>=Q(3,4) for r in range(s,p)))
    for r in range(p,q):
        tail = full ^ first(r)
        cover = [f[s | tail] for s in range(1 << r)]
        both = [u*v for u,v in zip(cover,reversed(cover))]
        assert all(u or v for u,v in zip(cover,reversed(cover)))
        for t in range(1,r+1):
            data = Counter()
            for (s,z),n in paths(r).items():
                if R(z,t)==r:
                    data[both[s]] += n
            B[r,t] = Q(data[1],sum(data.values()))
        b[r] = B[r,r]
        assert max(B[r,t] for t in range(1,r+1)) <= b[p]
        assert max(B[r,t] for t in range(1,p+1)) == B[r,p]
    groups = []
    d = 1
    while d <= q-p:
        end = min(q-1,p+2*d-2)
        size = max(sum(nu[t,r]*B[r,t] for r in range(p+d-1,end+1)) /
                   sum(nu[t,r] for r in range(p,end+1)) for t in range(1,end+1))
        groups.append((end,size))
        d *= 2
    cuts = 0
    for i in range(1,m+1):
        mean = Q(sum(n*(f[s | first(R(z,i))]-f[s])
                     for (s,z),n in paths(m).items()),total(m))
        cost = alpha*sum(C*sum(nu[i,r] for r in range(p,end+1))
                        for end,C in groups)
        base = sum(c(i,r)*a(m-r)/a(m) for r in range(p,m+1))
        bonus = sum(c(i,r)*a(m-r)/a(m) for r in range(early,p))
        assert mean >= gamma*base-cost+Q(1,4)*bonus
        cuts += 1
    for h in range(1,m+1):
        mean = Q(sum(n*(f[s | (full ^ first(prior_zero(z,m-h)))]-f[s])
                     for (s,z),n in paths(m).items()),total(m))
        pi = [c(h,m-v)*a(v)/a(m) for v in range(m+1)]
        overlap = sum(pi[v]*b[v] for v in range(p,q))
        reserve = sum(pi[early:p])
        assert mean >= gamma*sum(pi[:p])+overlap/2
        for end,C in groups:
            # A finite test, not a proposed absolute constant in (7).
            assert C*sum(pi[p:end+1]) <= 12*(overlap+reserve)
        cuts += 1
    return (1,cuts)


def main():
    check_split()
    check_kernel()
    eligible = cuts = 0
    for m in range(1,9):
        for f in dict.fromkeys(rules(m)):
            nr,nc = check_rule(m,f)
            eligible += nr
            cuts += nc
    print("Rules satisfying the local hypotheses:",eligible)
    print("Exact one-sided cut tests:",cuts)
    print("PASS. Finite checks are independent of the asymptotic constant.")


if __name__ == "__main__":
    main()
