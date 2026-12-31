"""Exact checks for excursion-cuts.tex. Run with Python 3.10+ and no -O."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, lcm

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

HALF = Q(1, 2)


def walks(m, k=0, l=0):
    """Enumerate walks from 2k to 2l by their up-step locations."""
    for up in combinations(range(1, 2*m+1), m-k+l):
        z, word, start = 2*k, 0, 0
        blocks = []
        for t in range(1, 2*m+1):
            z += 1 if t in up else -1
            if t % 2 and z > 0:
                word |= 1 << (t//2)
            if not z:
                blocks.append((1 << (t//2)) - (1 << start))
                start = t//2
        assert z == 2*l
        yield word, tuple(blocks)


@lru_cache(None)
def low(m):
    return Counter(word for word, blocks in walks(m))


def D(m, k=0):
    return comb(2*m, m-k) if m >= abs(k) else 0


def W(i, k):
    return Q(D(i, k), D(i)) if i >= 0 else Q(0)


def w(i, k):
    return W(i, k) - W(i-1, k)


def profiles(m):
    """Direct tables for all cuts and all lifts, and spectral atoms."""
    size, top = 1 << m, (1 << m)-1
    labels = list(product(range(m+1), repeat=2))
    base = list(walks(m))
    cuts, groups = {}, {}
    for i, h in labels:
        outside = ((1 << i)-1) | (size - (1 << (m-h)))
        counts = Counter()
        atoms = defaultdict(list)
        for word, blocks in base:
            active = sum(mask for mask in blocks if mask & outside)
            counts[word | active] += 1
            atoms[blocks, word & ~active].append(word)
        assert sum(counts.values()) == D(m)
        cuts[i, h] = counts
        if i+h >= m:
            assert counts == {top: D(m)}
            continue
        groups[i, h] = list(atoms.values())

        # Evaluate independently using sign moments, without block data.
        boundary = 0
        if i:
            boundary |= 1 << (i-1)
        if h:
            boundary |= 1 << (m-h)
        moments = Counter()
        for word, mass in low(m).items():
            if word & boundary == boundary:
                moments[word | outside] += mass * (1 << boundary.bit_count())
        if i and h:
            corr = sum(mass * (-1)**((word & boundary).bit_count())
                       for word, mass in low(m).items())
            moments[top] -= corr
        assert moments == counts

    lifts = {}
    for k, l in labels:
        direct = Counter(word for word, _ in walks(m, k, l))
        lifts[k, l] = direct
        assert sum(direct.values()) == D(m, k-l)
        extra = D(m, k-l) - Q(D(m, k)*D(m, l), D(m))
        assert extra >= 0
        mixture = Counter({top: extra})
        for (i, h), table in cuts.items():
            coefficient = w(i, k)*w(h, l)
            assert coefficient >= 0
            if coefficient:
                for word, mass in table.items():
                    mixture[word] += coefficient*mass
        assert direct == mixture
    return cuts, lifts, groups


@lru_cache(None)
def monotone(m):
    """All monotone truth tables by the two sections of the last bit."""
    if m == 0:
        return [(0,), (1,)]
    return [a+b for a in monotone(m-1) for b in monotone(m-1)
            if all(u <= v for u, v in zip(a, b))]


def families(m):
    for f in monotone(m):
        if f[-1] and not any(u and v for u, v in zip(f, reversed(f))):
            yield f


def project(f, m, p):
    """Split after p bits. Return X as a truth table, then x,y."""
    full_l = (1 << p)-1
    full_r = (1 << m)-(1 << p)
    X = [f[full_l | (r << p)] for r in range(1 << (m-p))]
    x = Q(sum(mass*X[r] for r, mass in low(m-p).items()), D(m-p))
    y = Q(sum(mass*f[l | full_r] for l, mass in low(p).items()), D(p))
    return X, x, y


def side(f, m, p):
    """Calculate a and d from the left-hand split in Section 6."""
    right = m-p
    X, _, y = project(f, m, p)
    rho = Q(D(p)*D(right), D(m))
    xi = HALF + Q(sum(v*X[r] for r, v in low(right).items() if not r & 2),
                  D(right))
    t = Q(sum(v*(1-X[r]) for r, v in low(right).items() if not r & 3),
          D(right))
    return (1-y)*xi, rho*(1-y)*t


def weights(f, m, gamma):
    support = [s for s, value in enumerate(f) if value]
    p = max((s & -s).bit_length() for s in support)
    q = min(s.bit_length() for s in support)
    assert 1 <= p <= q <= m
    for i in range(1, m+1):
        if all(s & (1 << (i-1)) for s in support):
            yield "common", {i: 2*gamma}
    if q == p:
        yield "same", {p: 2*gamma}
    if q == p+1:
        _, x, y = project(f, m, p)
        assert min(x, y) >= HALF
        a, b = HALF-y*(1-x), HALF-x*(1-y)
        assert a+b >= HALF
        yield "adjacent", {p: 2*gamma*a/(a+b), q: 2*gamma*b/(a+b)}
    if q == p+2 and f[((1 << m)-1) ^ (1 << p)]:
        reverse = [f[int(format(s, "0%db" % m)[::-1], 2)] for s in range(1 << m)]
        a, d = side(f, m, p)
        b, e = side(reverse, m, m+1-q)
        assert 0 <= d <= a and 0 <= e <= b and a+b <= HALF
        assert d+e <= HALF-gamma
        factor = 2*gamma/(HALF-d-e)
        yield "three", {p: factor*(a-d), p+1: factor*(HALF-a-b), q: factor*(b-e)}

def check(m):
    cuts, lifts, groups = profiles(m)
    all_tables = list(cuts.values()) + list(lifts.values())
    coordinates = [{i: sum(v for s, v in row.items() if s & (1 << (i-1)))
                    for i in range(1, m+1)} for row in all_tables]
    counts = Counter()
    for f in families(m):
        counts["families"] += 1
        gamma = Q(sum(n*f[s] for s, n in low(m).items()), D(m))
        assert 0 < gamma <= HALF
        H = [a-b for a,b in zip(f, reversed(f))]
        for label, atoms in groups.items():
            # V times D(m)*2^m. Multiplicities of excursion shapes cancel.
            moment = 0
            for atom in atoms:
                numerator = (1 << m)*sum(H[s] for s in atom)**2
                assert numerator % len(atom) == 0
                moment += numerator // len(atom)
            after = sum(n*f[s] for s, n in cuts[label].items())
            assert 2*after*(1 << m) >= 4*gamma*D(m)*(1 << m)-moment
        totals = [sum(n*f[s] for s, n in row.items()) for row in all_tables]
        for kind, lam in weights(f, m, gamma):
            counts[kind] += 1
            assert sum(lam.values()) == 2*gamma and min(lam.values()) >= 0
            den = lcm(*(x.denominator for x in lam.values()))
            integer_weights = {i: int(v*den) for i,v in lam.items()}
            for total, table in zip(totals, coordinates):
                assert total*den >= sum(v*table[i] for i,v in integer_weights.items())
    print("m =", m, dict(counts), flush=True)


if __name__ == "__main__":
    for m in range(1, 6):
        check(m)
    print("All exact checks passed.")
