"""Exact finite checks of local-defect.tex. Standard library only."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def first(x):
    return (1 << x) - 1


def total(m):
    return comb(2*m, m)


def a(s):
    return Q(total(s), 4**s)


def c(i, r):
    if i > r:
        return Q(0)
    if i == 0:
        return Q(int(r == 0))
    return Q(i, r) * a(i) * a(r-i)


@lru_cache(None)
def paths(m):
    """Direct enumeration, with words and zero times stored as bitmasks."""
    words = Counter()
    for pos in combinations(range(2*m), m):
        up = set(pos)
        height, word, zeros = 0, 0, 1
        for t in range(2*m):
            height += 1 if t in up else -1
            if t % 2 == 0 and height > 0:
                word |= 1 << (t//2)
            if height == 0:
                zeros |= 1 << ((t+1)//2)
        assert height == 0 and zeros & (1 << m)
        words[word, zeros] += 1
    assert sum(words.values()) == total(m)
    return words


def R(z, i):
    mask = z & ~first(i)
    return (mask & -mask).bit_length() - 1


@lru_cache(None)
def low(m):
    words = Counter()
    for (s, z), n in paths(m).items():
        words[s] += n
    return words


def profiles(m):
    for i in range(m+1):
        for h in range(m+1):
            data = Counter()
            for (s, z), n in paths(m).items():
                r = R(z, i)
                v = (z & first(m-h+1)).bit_length() - 1
                data[s, r, v, s | first(r) | (first(m) ^ first(v))] += n
            yield i, h, tuple(data.items())


@lru_cache(None)
def monotone(m):
    if m == 0:
        return 0, 1
    return tuple(lo | hi << (1 << (m-1))
                 for lo in monotone(m-1) for hi in monotone(m-1)
                 if not lo & ~hi)


def rules(m):
    if m <= 5:
        for mask in monotone(m):
            if mask:
                f = tuple(mask >> s & 1 for s in range(1 << m))
                if not any(u and v for u, v in zip(f, reversed(f))):
                    yield f
        return
    # Vary the deletions on a long prefix and add one opposite word.
    # The actual pivots are computed from each resulting function.
    for p in range(2, m):
        for q in range(p+1, m+1):
            x = 1 << (p-1)
            tail = first(m) ^ first(q-1)
            for mode in range(3):
                def rule(s):
                    if not s & x:
                        return int(s == first(m) ^ x)
                    if s & tail:
                        return 1
                    if mode == 0:
                        return 0
                    if mode == 1:
                        return int(q > p+1 and s & (1 << (q-2)) != 0)
                    return int(q > p+1 and s.bit_count() >= q-1)
                yield tuple(rule(s) for s in range(1 << m))


def kernel(m, p):
    nu = {(i, r): c(i, r)*a(m-r)/a(m)
          for i in range(m+1) for r in range(m+1)}
    w = {}
    for i in range(m+1):
        actual = Counter()
        for (s, z), n in paths(m).items():
            actual[R(z, i)] += n
        for r in range(m+1):
            assert actual[r] == total(m)*nu[i, r]       # (5)
        for t in range(p, m+1):
            w[i, t] = (Q(i, t)*a(i)/a(t)*c(p-i, t-i)
                       if 0 < i < p else Q(int(i == t)))
        for r in range(p, m+1):
            assert sum(w[i, t] * nu[t, r]
                       for t in range(p, r+1)) == nu[i, r]  # (6)
    return nu, w


kernel = lru_cache(None)(kernel)

def check(m, f, cuts):
    full = first(m)
    assert not any(u and v for u, v in zip(f, reversed(f)))
    assert all(not f[s] or f[s | (1 << k)] for k in range(m) for s in range(full+1))
    p = max((s & -s).bit_length() for s in range(full+1) if f[s])
    q = min(s.bit_length() for s in range(full+1) if f[s])
    ell = ((1 << (m-1)) - sum(f)).bit_length()
    if p >= q or m-q+1 < ell:
        return 0
    ranks = range(p, q)
    gamma = Q(sum(f[s]*n for s, n in low(m).items()), total(m))
    gap = 1 - 2*gamma
    nu, w = kernel(m, p)
    d, B, minus, hat, alpha = {}, Counter(), Counter(), Counter(), {}
    strong = Counter()
    for r in ranks:
        alpha[r] = Q(ell-r+p, m-r+1)
        d[r] = Q(sum((1-f[first(r) | s << r])*n for s, n in low(m-r).items()), total(m-r))
        tail = full ^ first(r)
        Y = [f[s | tail] for s in range(1 << r)]
        assert all(u or v for u,v in zip(Y, reversed(Y)))
        both = [u*v for u,v in zip(Y, reversed(Y))]
        K = {}
        for u in range(r):
            K[u] = Q(sum(n*both[s] for s, n in low(u).items()), total(u))
        for t in range(r+1):
            if t:
                data = Counter()
                for (s, z), n in paths(r).items():
                    if R(z, t) == r:
                        data[both[s]] += n
                B[r,t] = Q(data[1], data[0]+data[1])
                assert c(t, r)*B[r,t] == sum(a(u)*a(r-u-1)*K[u]/(2*(r-u))
                                               for u in range(t))           # (14)
            if t < p:
                data = Counter()
                for (s, z), n in paths(r).items():
                    if R(z, t) < p:
                        data[both[s]] += n
                        active = first(R(z,t))
                        strong[r,t] += n*Y[s | active]*Y[(first(r)^s) | active]
                minus[r,t] = Q(data[1], data[0]+data[1])
                strong[r,t] = Q(strong[r,t],data[0]+data[1])
                assert strong[r,t] >= minus[r,t]
                assert Q(data[0]+data[1], total(r)) == sum(
                    c(t, u)*a(r-u)/a(r) for u in range(t, p))
        for i in range(1, r+1):
            hat[r,i] = sum(w[i,t]*nu[t,r]*B[r,t]
                           for t in range(p, r+1))/nu[i,r]
            assert 0 <= hat[r,i] <= 1
    for t in ranks:
        assert gap >= sum(nu[t,r]*d[r]*(1-B[r,t])
                          for r in range(t,q))                           # (7)
    for i in range(m+1):
        T = sum(nu[i,r] for r in range(p,m+1))
        assert gap*T >= sum(nu[i,r]*d[r]*(1-hat[r,i]) for r in ranks)    # (8)
    env = {v:max(B[r,t] for r in range(v,q) for t in range(1,r+1)) for v in ranks}
    for i, h, data in cuts:
        L, D, F, gainL = Counter(), Counter(), Counter(), Counter()
        active = gainp = gainq = 0
        for (s, r, v, forced), n in data:
            gain = f[forced] - f[s]
            assert gain >= 0
            if r >= p or v < p:
                active += n
                gainp += n*gain
                if r < q and v >= q:
                    L[r] += n
                    gainL[r] += n*gain
                    F[r] += n*(1-f[forced])
                else:
                    assert f[forced]
            elif v < q:
                D[v] += n
                gainq += n*gain
        for r in ranks:
            assert F[r] <= alpha[r]*L[r]
            assert F[r] <= total(m)*nu[i,r]*d[r]
        assert 2*gainp >= 2*gamma*active - sum(
            (B[r,i]+hat[r,i])*F[r] for r in ranks)                      # (9)
        assert 2*gainq >= sum(strong[r,i]*D[r] for r in ranks)          # (10)
        for start in range(p,q+1):
            actual = gainp - sum(gainL[r] for r in range(p,start))
            size = active - sum(L[r] for r in range(p,start))
            assert actual >= gamma*size - sum(env[r]*F[r] for r in range(start,q))
    return len(cuts)


def main():
    tested = 0
    for m in range(1, 9):
        count = eligible = cutcount = 0
        cuts = tuple(profiles(m))
        for f in dict.fromkeys(rules(m)):
            count += 1
            n = check(m, f, cuts)
            eligible += int(n > 0)
            cutcount += n
        tested += cutcount
        print(f"m={m}: {count} rules, {eligible} eligible, {cutcount} cuts")
    assert tested > 0
    print(f"PASS, checked {tested} cuts with exact arithmetic.")


if __name__ == "__main__":
    main()
