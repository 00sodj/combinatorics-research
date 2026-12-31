"""Exact checks of selected identities in polynomial-spacing.tex.

All arithmetic is integral or rational. The small bridges here test the
ingredients of the argument, not its large-spacing hypothesis.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, lcm


def tables(n):
    if n == 0:
        return [0, 1]
    sub = tables(n-1)
    return [a | (b << (1 << (n-1))) for a in sub for b in sub if a & ~b == 0]


def bits(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def spectral(n):
    N = 1 << n
    full = N-1
    L = lcm(*range(1, n+1))
    scale = N*N*L
    tests = 0
    for fmask in tables(n):
        f = [(fmask >> i) & 1 for i in range(N)]
        if any(u and v for u, v in zip(f, reversed(f))):
            continue
        coeff = [u-v for u, v in zip(f, reversed(f))]
        for j in range(n):
            for i in range(N):
                if i >> j & 1:
                    continue
                k = i | (1 << j)
                coeff[i], coeff[k] = coeff[i] + coeff[k], coeff[i] - coeff[k]
        assert coeff[0] == 0
        masses = [(D, z*z*L, z*z*(L//D.bit_count()))
                  for D, z in enumerate(coeff) if z]
        M = 2 * N * L * sum(f)
        assert sum(weight for _, weight, _ in masses) == M
        for T in range(N):
            tests += 1
            c = a0 = V = 0
            for D, weight, share in masses:
                c += (D & T).bit_count()*share
                if not (D & ~T):
                    a0 += weight
                elif D & T:
                    V += weight
            count = sum(f[i | T] for i in range(N))
            g = 2*N*L*count-M
            delta = g-c
            u = min(c, scale-c)
            assert 0 <= u <= 35*n*delta
            EL = g - a0 - V
            assert n*(delta-EL) >= V and EL >= 0
            gc = sum(not (f[i | T] and f[(full ^ i) | T]) for i in range(N))
            assert a0*gc <= 16*N*(EL+V)
            if 2*c >= scale:
                alpha = Counter(i & ~T for i in range(N) if f[i])
                nx = 1 << T.bit_count()
                dev = sum(abs((2*f[y | T]-1)*nx - 2*alpha[y])
                          for y in range(N) if not y & T)
                assert dev*N*L <= 5*u+2*n*delta
    return tests


def bridges(m, k, l):
    for ups in combinations(range(2*m), m-k+l):
        height = 2*k
        word = 0
        zero = [0]
        for i in range(2*m):
            height += 1 if i in ups else -1
            if not i & 1 and height > 0:
                word |= 1 << (i//2)
            if height == 0:
                zero.append((i+1)//2)
        assert height == 2*l
        yield word, tuple(zero)


def d(m, k):
    return comb(2*m, m-k) if abs(k) <= m else 0


def identity(m):
    N = 1 << m
    full = N-1
    cuts = {(i,j):Counter() for i in range(m+1) for j in range(m+1)}
    parts = Counter()
    for word, zero in bridges(m, 0, 0):
        parts[zero] += 1
        for (a,b), counter in cuts.items():
            left = min(z for z in zero if z >= a)
            right = max(z for z in zero if z <= m-b)
            forced = ((1 << left)-1) | (N-(1 << right))
            counter[word | forced] += 1
    for zero, actual in parts.items():
        expected = 1
        for x, y in zip(zero, zero[1:]):
            size = y-x
            expected *= 2*comb(2*size-2, size-1)//size
        assert actual == expected
    weight = []
    for k in range(m+1):
        cumulative = [Fraction(d(i,k), d(i,0)) for i in range(m+1)]
        weight.append([a-b for a,b in zip(cumulative, [0]+cumulative)])
    scale = lcm(*(x.denominator for row in weight for x in row))
    weight = [[int(x*scale) for x in row] for row in weight]
    for k in range(m+1):
        for l in range(m+1):
            vals = Counter(w for w,_ in bridges(m,k,l))
            assert sum(vals.values()) == d(m,k-l)
            target = [0]*N
            for (a,b), counter in cuts.items():
                for w, cnt in counter.items():
                    target[w] += cnt*weight[k][a]*weight[l][b]
            remainder = d(m,k-l)*scale**2-d(m,k)*d(m,l)*scale**2//d(m,0)
            assert remainder >= 0
            target[full] += remainder
            assert target == [vals[w]*scale**2 for w in range(N)]
    return (m+1)**2*N, parts


def collisions(m, parts):
    # Coordinates are zero-based, so odd time 2*i+1 corresponds to i.
    mass = d(m,0)
    rows = []
    for zero, cnt in parts.items():
        block = tuple(next(u for u in zero if u > i) for i in range(m))
        rows.append((block, cnt))
    rho2 = {(i,j): Fraction((2*i+1)*(2*m-2*j-1), (2*j+1)*(2*m-2*i-1))
            for i in range(m) for j in range(i,m)}
    for (i,j), val in rho2.items():
        prob = Fraction(sum(c for h,c in rows if h[i] == h[j]), mass)
        assert val <= 144*prob**2 and prob**2 <= val

    # Consecutive constrained links within any sublist include all
    # temporally ordered disjoint intervals, including adjacent ones.
    joint = extremes = 0
    for mask in range(1, 1 << m):
        marks = bits(mask)
        r = len(marks)
        if r < 2:
            continue
        eta2 = max(rho2[i,j] for i,j in zip(marks, marks[1:]))
        for link in range(1, 1 << (r-1)):
            edges = [(marks[i],marks[i+1]) for i in bits(link)]
            prob = Fraction(sum(c for h,c in rows
                                if all(h[i] == h[j] for i,j in edges)), mass)
            bound = Fraction(1)
            for i,j in edges:
                bound *= rho2[i,j]
            assert prob**2 <= bound
            joint += 1
        for a in range(m):
            for b in range(m-a):
                discarded = Counter()
                reach = []
                for h,cnt in rows:
                    left = [h[p] <= h[a-1] if a else False for p in marks]
                    right = [h[p] >= h[m-b] if b else False for p in marks]
                    pos = [h[p] for p in marks]
                    i = max((u for u in range(r-1)
                             if left[u] and pos[u] == pos[u+1]), default=-1)
                    j = min((u for u in range(1,r)
                             if right[u] and not left[u] and pos[u] == pos[u-1]),
                            default=r)
                    reach.append((left, right, cnt))
                    if i >= 0 or j < r:
                        discarded[i,j] += cnt
                for (i,j),cnt in discarded.items():
                    hi = i >= 0
                    hj = j < r
                    assert not (hi and hj) or i+1 < j-1
                    pl = sum(c for L,R,c in reach if not hi or L[i])
                    pr = sum(c for L,R,c in reach if not hj or R[j])
                    both = sum(c for L,R,c in reach
                               if (not hi or L[i]) and (not hj or R[j]))
                    assert mass*both >= pl*pr
                    bound = eta2**(int(hi)+int(hj))
                    if hi and marks[i] > a-1:
                        bound *= rho2[a-1,marks[i]]
                    if hj and marks[j] < m-b:
                        bound *= rho2[marks[j],m-b]
                    assert Fraction(cnt, mass)**2 <= bound
                    assert Fraction(cnt,both)**2 <= (144*eta2)**(int(hi)+int(hj))
                    extremes += 1
    return joint, extremes


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    for n in range(1, 6):
        print(f'Fair cube r={n}: {spectral(n)} forcing tests')
    for m in range(1,8):
        tests, parts = identity(m)
        joint, extremes = collisions(m,parts)
        print(f'Bridge n={2*m}: {tests} word identities, {joint} '
              f'joint-link bounds, {extremes} nonempty extreme events')
    print('PASS: selected spectral and bridge checks with exact arithmetic.')


if __name__ == '__main__':
    main()
