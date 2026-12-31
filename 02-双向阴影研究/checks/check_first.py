"""Verify the smallest obstruction and the parity construction.

Run with Python 3.10 or later and assertions enabled. Only the Python
standard library is used. All comparisons use exact integers.
"""
from itertools import combinations
from math import comb
from functools import lru_cache


def masks(n, k):
    return [sum(1 << i for i in t) for t in combinations(range(n), k)]


def block_count(m, j, k, l):
    a = 2*j-1
    b = 2*m-a
    size = m-k+l
    return sum(comb(a, i)*comb(b, size-i)
               for i in range(max(0, j-k, size-b), min(a, size)+1))


def tabulate(m, family):
    """Direct union at every layer, including all k+l >= m."""
    return [[sum(any((s & ~t).bit_count() <= k for s in family)
                 for t in masks(2*m, m-k+l)) for l in range(m+1)]
            for k in range(m+1)]


def small_rank(m):
    full = (1 << (2*m))-1
    layer = masks(2*m, m)
    N = len(layer)//2
    pairs = [(s, full ^ s) for s in layer if s < (full ^ s)]
    assert len(pairs) == N
    rows, block = [], []
    for k in range(m+1):
        for l in range(m+1):
            planes = masks(2*m, m-k+l)
            # An integer bitset for the neighbourhood of each single set.
            rows.append({s: sum(1 << i for i,t in enumerate(planes)
                                if (s & ~t).bit_count() <= k) for s in layer})
            block.append([block_count(m,j,k,l) for j in range(1,m+1)])
    totals = [0]*(m+1)

    def visit(i, counts, size):
        if i == N:
            valid = sum(all(w.bit_count()*N >= size*h[j]
                            for w,h in zip(counts,block)) for j in range(m))
            totals[valid] += 1
            return
        visit(i+1, counts, size)
        for s in pairs[i]:
            visit(i+1, [w | d[s] for w,d in zip(counts,rows)], size+1)

    visit(0, [0]*len(rows), 0)
    assert sum(totals) == 3**N and not totals[0]
    print('m =',m,'all families',sum(totals),'by number of valid blocks',totals)


@lru_cache(None)
def triangle_cap(n, h):
    if h == 0:
        return 0
    return max(comb(d,2)+triangle_cap(n-1,h-d)
               for d in range(max(0, h-comb(n-1,2)),2*h//n+1))


def hand_bounds():
    assert [triangle_cap(5,h) for h in range(3,10)] == [1,1,2,4,4,5,7]
    assert [max(comb(d,2)+triangle_cap(5,h-d) for d in range(2,h//3+1))
            for h in range(6,12)] == [2,3,5,7,7,8]
    layer = masks(6,3)
    balls = [{y for y in layer if (x & y).bit_count() >= 2} for x in layer]
    assert {len(b) for b in balls} == {10}
    assert max(len(a & b) for a,b in combinations(balls,2)) == 6


def eight():
    m = 4
    layer = masks(8,4)
    L,R = 3,192
    family = {s for s in layer if s&L and s&R != R and
              (s&L == L or not s&R or s&4)}
    assert len(family) == 34 and not family.intersection(255 ^ s for s in family)
    for s in family:
        for i,j in combinations(range(8),2):
            if s >> j & 1 and not s >> i & 1:
                assert s ^ (1 << i) ^ (1 << j) in family
    scores = tabulate(m, family)
    assert scores == [[34,44,27,8,1],[44,67,56,28,8],[27,56,70,56,28],
                      [8,28,56,70,56],[1,8,28,56,70]]
    profiles = {}
    for j in range(1,5):
        block = [s for s in layer if (s&((1<<(2*j-1))-1)).bit_count() >= j]
        H = profiles[j] = tabulate(m, block)
        assert H == [[block_count(m,j,k,l) for l in range(5)] for k in range(5)]
        assert any(scores[k][l]*35 < 34*H[k][l] for k,l in [(2,0),(0,2)])
    total = [[profiles[2][k][l]+profiles[3][k][l] for l in range(5)] for k in range(5)]
    assert total == [[70,86,53,16,2],[86,130,111,56,16],[53,111,140,112,56],
                     [16,56,112,140,112],[2,16,56,112,140]]
    for k in range(5):
        for l in range(5):
            margin = 35*scores[k][l]-17*total[k][l]
            assert margin > 0 if k or l else margin == 0
    print('Eight-point shifted family: all four blocks excluded, '
          '(17/35,17/35) strictly feasible at all 24 nonbase tests.')
    print('Neighbourhood counts:',scores)
    print('Sum of block counts:',total)


def parity(m):
    a,b = (m+1)//2,m//2
    n,full = 2*m,(1 << (2*m))-1
    L,R = (1<<a)-1,((1<<b)-1) << (n-b)
    q = m-(m%2==0)
    Q = 1 | (1 << (n-1)) | (((1 << (q-2))-1) << a)
    assert Q.bit_count() == q and (L&Q).bit_count() == (R&Q).bit_count() == 1
    family = {s for s in masks(n,m) if s&L and s&R != R and
              (s&L == L or not s&R or (s&Q).bit_count()%2)}
    N = comb(n,m)//2
    dual = {s ^ full for s in family}
    assert not (family & dual) and len(family) == N-1
    for group,F in [(R,family),(L,dual)]:
        shadow = {s ^ (1 << i) for s in F for i in range(n) if s >> i & 1}
        possible = {s for s in masks(n,m-1) if s&group != group}
        assert shadow <= possible
        extra = possible - shadow
        assert not extra or (group == L and m%2 == 0 and m>=6 and extra == {Q})
    if m <= 6:
        table = tabulate(m,family)
        for k in range(m+1):
            for l in range(m+1):
                if k or l:
                    assert 2*table[k][l] >= block_count(m,a,k,l)+block_count(m,a+1,k,l)
                if k and l:
                    assert table[k][l] == comb(n,m-k+l)
    print('Parity construction, m =', m, 'size',len(family),'verified')


def depth_bounds():
    for m in range(4,151):
        a,b = (m+1)//2,m//2
        N = comb(2*m,m)//2
        assert comb(2*m,b) <= comb(2*m,a) < N
        for d in (b,a):
            for k in range(1,m+1):
                s = m-k
                full = comb(2*m,s)
                losses = comb(2*m-d,s-d) if s >= d else 0
                if d == a and not m%2 and m>=6 and k == 1:
                    losses += 1
                assert 2*losses <= full-block_count(m,m-d+1,k,0)
    print('All counting bounds at ranks 4 through 150 passed.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Do not use -O.')
    for r in (1,2,3):
        small_rank(r)
    hand_bounds()
    eight()
    for r in range(4,10):
        parity(r)
    depth_bounds()
    print('PASS')
