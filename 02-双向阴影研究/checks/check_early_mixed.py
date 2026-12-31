"""Finite rational checks for early-mixed.tex. Needs check_local_defect.py."""
from fractions import Fraction as Q
from check_local_defect import first, low, paths, profiles, rules, total

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def check_rule(m, f, data):
    full = first(m)
    p = max((x & -x).bit_length() for x in range(full+1) if f[x])
    q = min(x.bit_length() for x in range(full+1) if f[x])
    if p >= q:
        return (0,0,0)
    exact = 0
    H = {}
    for r in range(1,p):
        for v in range(m,p-1,-1):
            forced = first(r) | (full ^ first(v))
            success = Q(sum(n*f[forced | (w << r)] for w,n in low(v-r).items()),
                        total(v-r))
            if v == m:
                H[r] = success
            assert 1-success <= 2*(1-H[r])    # (3)
            exact += 1
    early = min(s for s in range(1,p+1)
                if all(H[r] >= Q(19,25) for r in range(s,p)))
    scales = []
    M = {}
    c = 1
    while c <= min(p,q-p):
        end = p+c-1
        M[c] = max(Q(sum(n*f[w | (full ^ first(end))]
                         for w,n in low(u).items()),total(u)) for u in range(p-c+1))
        scales.append(c)
        if c>1:
            assert M[c] <= M[c//2]
        c *= 2
    M[c] = Q(0)
    for i,h,profile in data:
        early1 = early2 = gain = overlap = pure_early = 0
        mass = [0]*(m+1)
        mixed = [0]*(m+1)
        for (w,r,v,y),n in profile:
            early1 += n*(early<=r<p<=v)
            early2 += n*(r<early<=v<p)
            pure_early += n*(early<=v<p)
            mass[v] += n
            if r < p <= v:
                mixed[v] += n
                gain += n*(f[y]-f[w])
                if v<q:
                    reflected = (full ^ w) | first(r) | (full ^ first(v))
                    overlap += n*f[y]*f[reflected]
        E = early1+early2
        assert 200*gain - (early1-early2) >= 50*overlap + E   # (4), w=1/200
        assert 4*gain >= overlap                              # (4), w=0
        d = 1
        while d <= q-p:
            end = min(q,p+2*d-1)
            P, Pstar = sum(mass[p:end]), sum(mixed[p:end])
            assert E*P >= min(pure_early,P)*Pstar              # (6)
            d *= 2
        demand = sum((M[c]-M[2*c])*sum(mixed[p:p+c]) for c in scales)
        # This is just a finite test, not a proposed absolute constant in (2).
        assert demand <= 12*(overlap+E)
    return (1,exact,len(data))


def main():
    tested = checks = cases = 0
    for m in range(1,9):
        data = tuple(profiles(m))
        for f in dict.fromkeys(rules(m)):
            t,c,n = check_rule(m,f,data)
            tested += t
            checks += c
            cases += n
    print("Nonzero intersecting increasing rules with p<q:",tested)
    print("Conditional bridge comparisons:",checks)
    print("Pairs of cuts checked:",cases)
    print("PASS. Finite checks do not establish the uniform asymptotic theorem.")


if __name__ == "__main__":
    main()
