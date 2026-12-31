"""Check the one-sided boundary estimate and the averaged projection on small cubes.

Use pi > 3 and directed lower bounds for the square roots, so these small
checks are exact. The proof in the paper is dimension-independent.
"""
from math import isqrt


def check(d):
    m = 1 << (d-1)
    scale = 10**6
    root = [isqrt(k*scale*scale) for k in range(d+1)]
    even = [v for v in range(2*m) if v.bit_count()%2 == 0]
    odd = [v for v in range(2*m) if v.bit_count()%2 == 1]
    where = {v:i for i,v in enumerate(even)}
    adjacent = [sum(1<<where[y ^ (1<<i)] for i in range(d)) for y in odd]
    # Precompute each projection directly from its shortened binary strings.
    # order[i][j] = bit of the even site matching the j-th odd site along i.
    orders = []
    for i in range(d):
        def omit(v):
            return (v & ((1 << i)-1)) | ((v >> (i+1)) << i)
        ev = list(map(omit, even))
        index = {v:k for k,v in enumerate(ev)}
        assert len(index) == m
        order = [1<<index[omit(y)] for y in odd]
        local = [sum(1<<index[omit(y) ^ (1<<j)] for j in range(d-1)) for y in odd]
        for j in range(m):
            assert order[j] + local[j] == adjacent[j] and not order[j] & local[j]
        orders.append((order,local))
    for a in range(1<<m):
        card = a.bit_count()
        counts = [(a & t).bit_count() for t in adjacent]
        assert sum(counts) == d*card
        lhs = [0]*(d+1)
        for order,local in orders:
            # Histogram comparison gives the radical identity without rounding.
            total = 0
            for bit,near in zip(order,local):
                if not (a & bit):
                    t = (a & near).bit_count()
                    total += root[t]
                    lhs[t] += 1
            assert 4*card*(m-card)*scale <= 3*m*total
        assert lhs == [(d-k)*counts.count(k) for k in range(d+1)]
    return 1 << m


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Do not use -O')
    hits = 0
    for d in range(1,6):
        count = check(d)
        hits += d*count
        print(f'Q{d}: {count} even subsets, {d} matching directions.')
    print('PASS:',hits,'individual projections, one-sided inequalities and radical histograms.')
