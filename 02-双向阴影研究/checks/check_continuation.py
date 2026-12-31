"""Exact finite checks for free-continuation.tex. Python 3.10+, no dependencies."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache

if not __debug__:
    raise SystemExit("Assertions must be enabled.")


def bits(t):
    return (1 << t) - 1


_cen = [1]


def cen(n):
    while n >= len(_cen):
        k = len(_cen)
        _cen.append(_cen[-1]*(4*k-2)//k)
    return _cen[n]


@lru_cache(None)
def cat(n):
    return cen(n) // (n+1)


def a(n):
    return Q(cen(n), 4**n)


def last(z, t):
    return (z & bits(t+1)).bit_length()-1


def ret(z, t):
    w = z & ~bits(t)
    assert w
    return (w & -w).bit_length()-1


@lru_cache(None)
def free(n):
    """Exact path counts, with final height divided by 2."""
    if not n:
        return Counter({(0, 0, 1): 1})
    out = Counter()
    for (h, s, z), k in free(n-1).items():
        for up in (-1, 1):
            pos = 2*h+up > 0
            for nxt in (-1, 1):
                end = h+(up+nxt)//2
                out[end, s | (pos << (n-1)), z | ((end == 0) << n)] += k
    assert sum(out.values()) == 4**n
    return out


@lru_cache(None)
def bridge(n):
    w = Counter({(s, z): k for (h, s, z), k in free(n).items() if not h})
    assert sum(w.values()) == cen(n)
    return w


@lru_cache(None)
def signs(n):
    w = Counter()
    for (_, s, _), k in free(n).items():
        w[s] += k
    assert w[bits(n)] == cen(n)
    return w


@lru_cache(None)
def completions(n, h, budget):
    """Walk from twice h to zero, at most budget positive odd signs."""
    if budget < 0 or abs(h) > n:
        return 0
    if h > 0 and budget < h:
        return 0
    if not n:
        return int(h == 0)
    return sum(completions(n-1, h+(x+y)//2, budget-(2*h+x > 0))
               for x in (-1, 1) for y in (-1, 1))


def sparse():
    atom_count = ratio_count = 0
    # Exact enumeration of the joint atoms of signs and zero indices.
    for ell in (1, 2, 3):
        for n in (37*ell, 80*ell):
            for b in range(3*ell+1):
                atoms, admitted = Counter(), Counter()
                for (h, s, z), k in free(b).items():
                    atoms[s,z] += k
                    admitted[s,z] += k*completions(n-b, h, ell-1-s.bit_count())
                assert sum(admitted.values()) == ell*cat(n)
                for key, mass in atoms.items():
                    assert admitted[key]*n*4**b <= 64*ell*cen(n)*mass
                    atom_count += 1
            completions.cache_clear()
    # First-return ratio used in Section 2, computed with integer counts.
    for ell in (1, 2, 3, 5, 8, 13, 21, 34):
        for n in (37*ell, 128*ell):
            for u in sorted({0, 1, ell//2, ell, 2*ell, 3*ell}):
                N = n-u
                bnd = [2*cat(j-1)*cat(N-j)*min(ell, N-j+1)
                       for j in range(1, N+1)]
                mass = sum(bnd)
                for t in range(3*ell-u+1):
                    assert n*mass*4**(u+t) <= 64*ell*cen(n)*cen(t)
                    ratio_count += 1
                    mass -= bnd[t]
    return atom_count, ratio_count


@lru_cache(None)
def increasing(n):
    if not n:
        return (0, 1)
    return tuple(l | (h << (1 << (n-1))) for l in increasing(n-1)
                 for h in increasing(n-1) if l & ~h == 0)


def gates(n):
    if n <= 4:
        for mask in increasing(n):
            yield tuple(mask >> s & 1 for s in range(1 << n))
        return
    for gate in (1, bits(n), bits(n)//3, 1 << (n-1), bits(n) ^ 1):
        for b in range(1, gate.bit_count()+1):
            yield tuple(int((s & gate).bit_count() >= b) for s in range(1 << n))


def transfer():
    comparisons = reconstructions = 0
    for D in range(1, 9):
        floor = (D+1)//2
        # b means the no-zero condition in H, measured after u.
        for b in range(1, floor+1):
            hfree, ux = Counter(), Counter()
            lastlaw = Counter()
            for (_, s, z), k in free(D).items():
                if last(z, b) == 0:
                    hfree[s] += k
                for xi in range(floor, D+1):
                    v = last(z, xi)
                    lastlaw[v] += k
                    if last(z, b) == 0:
                        assert not v or v > b
                        ux[s & bits(v) | (bits(D) ^ bits(v))] += k
            for v in range(D+1):
                mass = sum(cen(v)*cen(xi-v)*4**(D-xi)
                           for xi in range(max(v, floor), D+1))
                assert mass == lastlaw[v]
            for G in gates(D):
                h = sum(k*G[s] for s, k in hfree.items())
                assert h*(D-floor+1) <= sum(k*G[s] for s, k in ux.items())
                for run in range(b, D+1):
                    # Free continuation after run forced positives.
                    need = sum(k*G[bits(run) | (s << run)]
                               for s, k in signs(D-run).items())
                    assert cen(run)*need <= 2*h
                    comparisons += 1
    # Rebuild a prefix of size v by reflecting the bridge after u.
    for v in range(2, 9):
        for b in range(v):
            data = Counter()
            for u in range(b+1):
                for (t, z1), k1 in bridge(u).items():
                    for (s, z2), k2 in bridge(v-u).items():
                        if last(z2, b-u) == 0:
                            w = t | ((bits(v-u) ^ s) << u)
                            z = z1 | (z2 << u)
                            assert last(z, b) == u
                            data[w, z] += k1*k2
                            reconstructions += 1
            assert data == bridge(v)
    return comparisons, reconstructions


def rule(m, p, q):
    """An increasing intersecting rule with a sharp terminal requirement."""
    tail = bits(m) ^ bits(q-1)
    x = 1 << (p-1)
    return tuple(int(bool(s & tail) and
                     (bool(s & x) or s == (bits(m) ^ x)))
                 for s in range(1 << m))


def localized():
    tests = positive_losses = strict = 0
    for m in range(4, 10):
        for q in range(3, (m+5)//3+1):
            ell = q-2
            for p in range(2, q):
                f = rule(m, p, q)
                assert bits(m-1)+1-sum(f) == (1 << ell)-1
                assert not any(u and v for u, v in zip(f, reversed(f)))
                assert p == max((s & -s).bit_length() for s, ok in enumerate(f) if ok)
                assert q == min(s.bit_length() for s, ok in enumerate(f) if ok)
                assert m-q+1 >= 2*ell
                gamma = Q(sum(k*f[s] for (s,_), k in bridge(m).items()), cen(m))
                charge = Counter()
                for r in range(p, q):
                    for t in range(1, r+1):
                        edges = [(s, k) for (s, z), k in bridge(r).items()
                                 if ret(z,t) == r]
                        count = sum(k for _,k in edges)
                        def both(s, suffix):
                            return f[s | (suffix << r)] * f[(bits(r)^s) | (suffix << r)]
                        fail = actual = sharper = projected = 0
                        for s, k in edges:
                            for (x,_), b in bridge(m-r).items():
                                if not f[bits(r) | (x << r)]:
                                    assert x.bit_count() < ell
                                    fail += b*k
                                    actual += b*k*both(s, bits(m-r)^x)
                            for x, b in signs(q-1-r).items():
                                extra = bits(m-r)^bits(q-1-r)
                                sharper += k*b*both(s, x | extra)
                            projected += k*both(s, bits(m-r))
                        sharper = Q(sharper, 4**(q-1-r))*cen(m-r)
                        assert sharper <= projected*cen(m-r)
                        strict += int(sharper < projected*cen(m-r))
                        assert actual*m <= 72*ell*sharper
                        defect = sum(k*(1-f[s]-f[bits(m)^s])
                                     for (s,z),k in bridge(m).items() if ret(z,t) == r)
                        assert defect >= fail-actual
                        charge[t] += actual
                        assert count*cen(m-r) == sum(
                            k for (_,z),k in bridge(m).items() if ret(z,t) == r)
                for i in range(m+1):
                    conv = Q(0)
                    for t in range(p, q):
                        if 0 < i < p:
                            conv += (Q(i,t)*a(i)/a(t)*Q(p-i,t-i)
                                     *a(p-i)*a(t-p)*charge[t])
                        elif i == t:
                            conv += charge[t]
                    for h in range(m+1):
                        active = gain = 0
                        for (s,z), k in bridge(m).items():
                            r, v = ret(z,i), last(z,m-h)
                            if r >= p or v < p:
                                forced = s | bits(r) | (bits(m)^bits(v))
                                active += k
                                gain += k*(f[forced]-f[s])
                        loss = gamma*active - gain
                        assert 2*loss <= charge[i]+conv
                        if h >= ell:
                            assert loss <= 0
                        positive_losses += int(loss > 0)
                        tests += 1
    assert positive_losses and strict
    return tests, positive_losses, strict


def grouped():
    # For the preceding example with p=2 and q=ell+2, overlap at r
    # requires the two possible orientations of the singleton {2}.
    # The common free continuation must also have all positive signs.
    checks = total_groups = extensions = 0
    for ell in (2, 3, 5, 8, 13, 16, 31, 48, 64):
        p, q = 2, ell+2
        m = 40*ell
        powers = [1 << k for k in range(ell.bit_length())]
        N = {d:min(q-1,p+2*d-2) for d in powers}
        nu, real = Counter(), Counter()
        for r in range(p, q):
            for t in range(1, r+1):
                first_zero = cen(t)*cen(r-t)*t//r
                both = (2*int(t == 2) if r == 2 else
                        2*sum(cat(u-2)*cat(r-u-1) for u in range(2,t)))
                if r <= 8:
                    assert first_zero == sum(k for (_,z),k in bridge(r).items()
                                             if ret(z,t) == r)
                    assert both == sum(k for (s,z),k in bridge(r).items()
                                       if ret(z,t) == r and s in (2, bits(r)^2))
                nu[t,r] = first_zero*cen(m-r)
                real[t,r] = both*cen(m-r)*a(q-1-r)
        C = Counter()
        for t in range(1, q):
            a0 = max(t,p)
            pieces = []
            for d in powers:
                if d >= 2*a0 or t > N[d]:
                    continue
                end = N[d] if d < a0 else q-1
                extensions += int(end > N[d])
                den = sum(nu[t,r] for r in range(p,N[d]+1))
                vals = range(p+d-1,end+1)
                pieces.extend(r for r in vals if t <= r)
                assert sum(nu[t,r] for r in vals) <= 8*den
                C[d] = max(C[d],sum((real[t,r] for r in vals),Q(0))/den)
                total_groups += 1
            assert pieces == list(range(a0,q))
        T = {d:max(C[b] for b in powers if b >= d) for d in powers}
        for t in range(1,q):
            raw = sum(real[t,r] for r in range(p,q))
            budget = sum(T[d]*sum(nu[t,r] for r in range(p+d-1,N[d]+1))
                         for d in powers)
            assert raw <= 12*budget
        # i=0 and 1. Both orientations imply a zero at 1. Therefore
        # Q* dominates the unforced gain even for the latter cut.
        for J in sorted({1,2,3,4,5,7,ell//2+1,ell,ell+1,2*ell,m-p}):
            end = min(J+p,q)
            # We suppress h*a_h/a_m, common to all V weights.
            weights = {v:a(v)*a(J+p-v-1)/(m-v) for v in range(p,end)}
            Q0 = sum(weights[v]*Q(2*cat(v-2),cen(v)) for v in weights)
            charges = {d:C[d]*sum(weights[v] for v in weights if v<=N[d])
                       for d in powers}
            upper = sum(charges[d] for d in powers if d<J)
            upper += max((charges[d] for d in powers if d>=J),default=Q(0))
            assert upper <= 32*Q0
            checks += 1
    return total_groups, extensions, checks


if __name__ == "__main__":
    print("Sparse atoms and conditional ratios", *sparse(), flush=True)
    print("Cut tests, positive losses and improved projections", *localized(), flush=True)
    print("Extension and reconstruction tests", *transfer(), flush=True)
    print("Allowed groups, extended groups and summed right comparisons", *grouped())
    print("PASS, all continuation checks completed with exact arithmetic.")
