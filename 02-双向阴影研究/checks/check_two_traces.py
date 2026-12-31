"""Finite checks for Intersecting traces on opposite sides.
Pure Python 3.10+. No files, numerical solvers or bridge routines.
"""
from itertools import combinations
from math import comb


def sets(n, d):
    return [sum(1 << j for j in t) for t in combinations(range(n), d)]


def families(A, L, R, shifted):
    # Lex order has all earlier compressions before their sources.
    flags = [(a & L, R & ~a) for a in A]
    for i, a in enumerate(A):
        x, y = flags[i]
        if not x or not y:
            continue
        assert not shifted or all(j < i for j, b in enumerate(A)
                   if (a ^ b).bit_count() == 2 and
                   ((b ^ a) & -(b ^ a)) & b)
    allowed = [sum(1 << j for j,(z,w) in enumerate(flags) if z & x and w & y)
               for x, y in flags]
    index = {a:i for i, a in enumerate(A)}
    needed = []
    for a in A:
        req = 0
        if shifted:
            for j in range(1, a.bit_length()):
                if a >> j & 1 and not a >> (j-1) & 1:
                    req |= 1 << index[a ^ (3 << (j-1))]
        needed.append(req)

    # Extend only by larger indices. For shifted families, all adjacent
    # left shifts must be present already, hence so must all left shifts.
    def visit(F, choices):
        if F:
            yield F
        while choices:
            bit = choices & -choices
            choices ^= bit
            i = bit.bit_length()-1
            if allowed[i] & bit and not needed[i] & ~F:
                yield from visit(F | bit, choices & allowed[i])
    yield from visit(0, (1 << len(A))-1)


def raw_counts(m, s, shifted):
    r = m+1-s
    n = 2*m
    t, u = 2*s-1, 2*r-1
    L = (1 << t)-1
    R = ((1 << n)-1) ^ L
    A = sets(n, m)
    H = sum(1 << j for j,a in enumerate(A) if (a & L).bit_count() >= s)
    N = len(A)//2
    assert H.bit_count() == N
    def indices(F):
        while F:
            bit = F & -F
            yield bit.bit_length()-1
            F ^= bit
    b = max(t, u)
    rows = []
    for k in range(m+1):
        for l in range(m+1):
            if k+l == 0:
                continue
            targets = sets(n, m-k+l)
            # Bit masks of actual neighbours, using |A minus B| <= k.
            masks = [sum(1 << j for j,y in enumerate(targets)
                         if (a & ~y).bit_count() <= k) for a in A]
            Z = [2*k+2*(y&L).bit_count()-t for y in targets]
            wanted = sum(1 << j for j,z in enumerate(Z) if z > 0)
            actual = 0
            for i in indices(H):
                actual |= masks[i]
            assert wanted == actual
            top = max(Z)
            assert top == min(t+2*k,u+2*l)
            B = Z.count(top)
            assert B == comb(t,(t+top)//2-k)*comb(u,(u+top)//2-l)
            rows.append((masks, actual.bit_count(), B))
    count = 0
    for F in families(A,L,R,shifted):
        count += 1
        g = F.bit_count()
        assert g <= N and (g != N or F == H)
        source = tuple(indices(F))
        for masks, h, B in rows:
            joined = 0
            for j in source:
                joined |= masks[j]
            slack = joined.bit_count()*N - g*h
            assert slack*N*m*(b-m+2) >= (b+1)*B*g*(N-g)
            assert (slack == 0) == (g == N)
    return count, count*len(rows)


def maximal(n):
    # A maximal intersecting family contains exactly one side of
    # each complementary pair. Try both, checking disjointness directly.
    full = (1 << n)-1
    pairs = [(x,full ^ x) for x in sorted(range(1 << (n-1)),key=int.bit_count)]
    def extend(accepted):
        if len(accepted) == len(pairs):
            yield set(accepted)
            return
        for x in pairs[len(accepted)]:
            if x and all(z & x for z in accepted):
                yield from extend(accepted+(x,))
    return list(extend(()))


def gap(s,r,d):
    val = 0
    for i in range(1,d+1):
        A, B = comb(2*s-1,s-i),comb(2*r-1,r-i)
        P, Q = comb(s+d-1,d-i),comb(r+d-1,d-i)
        val += P*B+Q*A-2*P*Q
    return val


def min_gap(s,r,closed):
    m = s+r-1
    N = comb(2*m,m)//2
    # Check every product of maximal intersecting projections. A
    # subfamily can only increase its deficit at any fixed witness.
    prod = witnesses = tight = 0
    for L in closed[2*s-1]:
        for R in closed[2*r-1]:
            V = {(x,y) for x in L for y in R if x.bit_count()-s == y.bit_count()-r}
            D = N-len(V)
            prod += 1
            assert D >= 0
            exceptions = [(x,y) for x,y in V if x.bit_count() < s]
            for X,Y in exceptions:
                d = s-X.bit_count()
                witnesses += 1
                bound = gap(s,r,d)
                assert D >= bound >= gap(s,r,1)
                if D == bound:
                    tight += 1
                    for x,y in V:
                        if x.bit_count() < s:
                            assert X & x == X and Y & y == Y
                        else:
                            assert X & x and Y & y
    return prod, witnesses, tight


def attaining(s,r,d):
    # Count the prescribed construction directly by tracing its members.
    m = s+r-1
    X0, Y0 = (1 << (s-d))-1, (1 << (r-d))-1
    def projection(w, base):
        ls = set()
        for a in range(1 << (2*w-1)):
            if a.bit_count() < w:
                ok = a & base == base
            else:
                ok = bool(a & base)
            if ok:
                ls.add(a)
        assert len(ls) == 1 << (2*w-2)
        assert all(a & b for a in ls for b in ls)
        return [sum(a.bit_count()==i for a in ls) for i in range(2*w)]
    L = projection(s,X0)
    R = projection(r,Y0)
    count = sum(L[s+i]*R[r+i] for i in range(-min(s,r),min(s,r)))
    assert count == comb(2*m,m)//2-gap(s,r,d)


def main():
    assert __debug__
    for m in range(1,5):
        checks = [raw_counts(m,s,m==4) for s in range(1,m+1)]
        print("m =",m,"shifted" if m==4 else "all",checks)
    closed = {i:maximal(i) for i in (3,5)}
    assert [len(closed[i]) for i in (3,5)] == [4,81]
    for s,r in ((2,2),(2,3),(3,3)):
        print("projection ranks",s,r,"products, witnesses, equalities",min_gap(s,r,closed))
    count = 0
    for s in range(2,7):
        for r in range(2,s+1):
            for d in range(1,r):
                attaining(s,r,d)
                count += 1
    print("attaining examples",count)
    print("PASS: trace gap, uniqueness tests, and direct neighbourhood counts.")


if __name__ == "__main__":
    main()
