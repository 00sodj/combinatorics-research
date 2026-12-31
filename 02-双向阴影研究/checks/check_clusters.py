"""Exact checks for two-clusters.tex. Use standard Python 3.10+ without -O."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("Enable assertions.")

stats = Counter()


def C(t, z):
    return 0 if abs(z) > t or (t+z) % 2 else comb(t, (t+z)//2)


def walks(m, k, l, marks):
    """Word counts on a lifted bridge by the mark transition kernels."""
    state = {2*k: (1,)}
    t = 0
    for i, s in enumerate(marks):
        after = defaultdict(lambda: [0]*(2 << i))
        for z, weights in state.items():
            for y in range(max(z-s+t, 2*l-2*m+s), min(z+s-t, 2*l+2*m-s)+1, 2):
                count = C(s-t, y-z)
                offset = 1 << i if y > 0 else 0
                row = after[y]
                for w, mass in enumerate(weights):
                    row[w+offset] += mass*count
        t, state = s, after
    result = tuple(sum(row[w]*C(2*m-t, 2*l-z) for z,row in state.items())
                   for w in range(1 << len(marks)))
    assert sum(result) == C(2*m, 2*k-2*l)
    return result


def cuts(m):
    """Build independent deterministic-cut counts by enumerating low paths."""
    table = {(i,h): [0]*(1 << m) for i,h in product(range(m+1), repeat=2)}
    joint = Counter()
    for up in combinations(range(1,2*m+1), m):
        z = word = first = 0
        blocks = []
        for t in range(1,2*m+1):
            z += 1 if t in up else -1
            if t % 2 and z > 0:
                word |= 1 << (t//2)
            if z == 0:
                blocks.append((1 << (t//2))-(1 << first))
                first = t//2
        for s in range(1,m):
            if ((1 << s)-1) & ~blocks[0] == 0 and (
                    ((1 << m)-(1 << s)) & ~blocks[-1] == 0):
                joint[s] += 1
        for (i,h), counts in table.items():
            ends = (1 << i)-1 | ((1 << m)-(1 << (m-h)))
            active = sum(b for b in blocks if b & ends)
            counts[word | active] += 1
    return table, joint


@lru_cache(None)
def increasing(r):
    if not r:
        return [(0,), (1,)]
    return [a+b for a in increasing(r-1) for b in increasing(r-1)
            if all(u <= v for u,v in zip(a,b))]


def mass(counts, f):
    return sum(v*z for v,z in zip(counts, f))


def test_rules(m, marks):
    r, D = len(marks), C(2*m,0)
    lifts = {(k,l): walks(m,k,l,marks) for k,l in product(range(m+1),repeat=2)}
    low = lifts[0,0]
    if m == r:
        table, joint = cuts(m)
        assert tuple(table[0,0]) == low
    else:
        # For two adjacent pairs of observations, each group stays in
        # one excursion exactly when its one intermediate height is nonzero.
        a,b,c,d = marks
        assert b == a+2 and d == c+2
        u,v = a+1,c+1
        joint = {2: D-C(u,0)*C(2*m-u,0)-C(v,0)*C(2*m-v,0)
                 +C(u,0)*C(v-u,0)*C(2*m-v,0)}
        table = {}
    rows = list(lifts.values())+list(table.values())
    coords = [[sum(value for w,value in enumerate(row) if w >> i & 1)
               for i in range(r)] for row in rows]
    labels = list(lifts)
    top = (1 << r)-1
    same = sum(value*(1 if (w & 1) == (w >> (r-1)) else -1)
               for w,value in enumerate(low))
    for f in increasing(r):
        if not f[-1] or any(x and y for x,y in zip(f,reversed(f))):
            continue
        stats["families"] += 1
        p = max((w & -w).bit_length()-1 for w,b in enumerate(f) if b)
        q = min(w.bit_length()-1 for w,b in enumerate(f) if b)
        assert p <= q
        E = [int(bool(w >> p & 1) and not f[w] and not f[top^w])
             for w in range(1 << r)]
        old = mass(low,f)
        assert 2*(mass(low,E)+old) == D
        after = [mass(row,f) for row in rows]
        error = [mass(lifts[k,0], E) for k in range(m+1)]
        axis = all(error[k]*D <= (D-2*old)*coords[k*(m+1)][p]
                   for k in range(m+1))
        a,b = min(marks),marks[q]
        if 355**2*(2*m)*(b-a) <= 4*113**2*a*(2*m-b):
            assert axis
            stats["short left"] += 1
        for t,(k,l) in enumerate(labels):
            assert D*(coords[t][p]-after[t]) <= C(2*m,2*l)*error[k]
            assert D*coords[t][p] >= C(2*m,2*l)*coords[k*(m+1)][p]
            if axis:
                assert D*after[t] >= 2*old*coords[t][p]
            stats["one-sided inequalities"] += 1
        for s, G in joint.items():
            if f[(1 << s)-1] or f[(1 << r)-(1 << s)]:
                continue
            assert 4*old <= 2*D-G+same
            if 3*G >= 2*D+same:
                assert 2*old <= G
            if 2*old <= G:
                for number, heights in zip(after,coords):
                    # The two independent maxima test all pairs of anchors.
                    assert D*number >= old*(max(heights[:s])+max(heights[s:]))
                    stats["two-group rows"] += 1


def check_excursions():
    pi_lo, pi_hi = Q(314,100),Q(22,7)
    # Verify correlation two ways: sign disagreement and zero delimitation.
    for n in range(4,42,2):
        D = C(n,0)
        for s,t in combinations(range(1,n,2),2):
            L, T = t-s,n-t
            split = 4*sum(C(s,u)*C(L,u+v)*C(T,v)
                          for u in range(1,s+1,2) for v in range(1,T+1,2))
            same = sum(C(i,0)*C(n-j,0)*2*comb(j-i-2,(j-i-2)//2)//((j-i)//2)
                       for i in range(0,s,2) for j in range(t+1,n+1,2))
            assert same+split == D
            assert same**2*t*(n-s) <= D**2*s*(n-t)
            assert split**2*s*(n-t)*355**2 <= 4*D**2*n*(t-s)*113**2
            rho_sq = Q(s*(n-t),t*(n-s))
            assert (Q(split,D)**2*pi_lo**2/4)**2 >= (
                rho_sq*(1-rho_sq)**2*Q(L,L+1)**2)
            stats["excursion pairs"] += 1

    # Conservative rational bounds 3.14 < pi < 22/7.
    pi_lo, pi_hi = Q(314,100),Q(22,7)
    r0_sq = pi_hi**2/(pi_hi**2+4)
    assert Q(17,20)**2 > r0_sq
    assert 6/(13*pi_lo) < Q(15,100)
    assert 16*(Q(2,338)+Q(16,338**2)) < 4/pi_hi**2
    assert Q(17,20)*(1-Q(17,20)**2)*Q(16,17) > Q(6,13)**2
    # Actual non-singleton groups meeting the explicit width criterion.
    n = 4096
    D = C(n,0)
    for a,c in ((1025,3069), (2041,2045), (1101,2101)):
        assert all(169*n*2 <= x*(n-x-2) for x in (a,c))
        u,v = a+1,c+1
        G = (D-C(u,0)*C(n-u,0)-C(v,0)*C(n-v,0)
             +C(u,0)*C(v-u,0)*C(n-v,0))
        rho_sq = Q(a*(n-c-2),(c+2)*(n-a))
        if rho_sq < r0_sq:
            assert 3*G > 2*D and Q(3*G-2*D,D)**2 > rho_sq
        else:
            assert pi_hi**2*n*(c+2-a) < 4*a*(n-c-2)
        stats["non-singleton cluster examples"] += 1


if __name__ == "__main__":
    for m in range(1,6):
        test_rules(m, tuple(range(1,2*m,2)))
    test_rules(20,(9,11,29,31))
    check_excursions()
    print(dict(stats))
    print("All rational checks passed.")
