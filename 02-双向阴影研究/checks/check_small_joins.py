"""Exhaustive check of three single-position tests for m <= 6.

Run python -I -B -S check_small_joins.py. The ordering of coordinates is
least significant bit first. All inequalities are tested over integers.
"""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def size(m):
    return comb(2*m, m)


def words(m):
    return range(1 << m)


@lru_cache(None)
def upsets(m):
    if not m:
        return (0, 1)
    offset = 1 << (m-1)
    smaller = upsets(m-1)
    return tuple(a | (b << offset)
                 for a in smaller for b in smaller if a & b == a)


def rules(m):
    """Return section indices. The high section must avoid reversed low."""
    sections = upsets(m-1)
    split = 1 << (m-1)
    for i, low in enumerate(sections):
        forbidden = int(format(low, f"0{split}b")[::-1], 2)
        if low & forbidden:  # incompatible with low contained in high
            continue
        for j, high in enumerate(sections):
            if high and high & low == low and not high & forbidden:
                yield i, j


@lru_cache(None)
def counts(m, k=0, l=0):
    """Signs of all length-2m walks from 2k to 2l, with multiplicity."""
    states = {(2*k, 0): 1}
    for step in range(1, 2*m+1):
        following = Counter()
        for (height, word), n in states.items():
            for h in [height-1, height+1]:
                new = word | (1 << (step//2)) if step % 2 and h > 0 else word
                following[h, new] += n
        states = following
    row = tuple(states[2*l, w] for w in words(m))
    assert sum(row) == comb(2*m, m-k+l)
    return row


def bridges(m):
    data = Counter()
    for up in combinations(range(1, 2*m+1), m):
        word = height = 0
        zeros = [0]
        for j in range(1, 2*m+1):
            height += 1 if j in up else -1
            if j % 2 and height > 0:
                word |= 1 << (j//2)
            if height == 0:
                zeros.append(j//2)
        data[word, tuple(zeros)] += 1
    check = Counter()
    for (word, zeros), n in data.items():
        check[word] += n
    assert tuple(check[w] for w in words(m)) == counts(m)
    return data


def test_rows(m):
    """Rows are indexed by test, candidate anchor, and word."""
    rows = []
    zero = (0,) * (1 << m)
    for j in range(m):
        for k in range(m-j):
            left, right, both = [list(zero) for _ in range(3)]
            for w, a in enumerate(counts(j)):
                left[w | ((1 << m) - (1 << j))] += a * size(k)
                # Reversing the second bridge preserves its law.
                for v, b in enumerate(counts(k)):
                    t = w | (v << (m-k))
                    both[t] += a*b
                    both[t | ((1 << (m-k)) - (1 << j))] += a*b
            for v, b in enumerate(counts(k)):
                right[(v << (m-k)) | ((1 << (m-k))-1)] += b * size(j)
            for side in [left, right]:
                margin = tuple(i-jj for i, jj in zip(side, both))
                rows.append([margin if j <= s < m-k else zero for s in range(m)])
    return rows


def binom(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def g(r, t):
    return Q(r*size(r)*size(t-r), t*size(t))


def check_differences(m, k, l, act, touched):
    for s in range(1, m):
        eq = binom(2*s, s-k) * binom(2*m-2*s, m-s+l) * (s*(k+l)-m*k)
        assert (touched[s]-touched[s-1])*2*s*(m-s) == eq
        diff = 0
        if k+l < m and k <= s <= m-l:
            diff = size(s)*size(m-s)*(g(l, m-s)-g(k, s))
        assert act[s]-act[s-1] == diff


def cut_and_mixed_rows(m):
    data = bridges(m)
    cut, mixed = [], []
    N = size(m)
    base = counts(m)
    for k, l in product(range(m+1), repeat=2):
        lifted = counts(m, k, l)
        gain = [0] * (1 << m)
        act = [0] * m
        for (w, zeros), n in data.items():
            r = min(v for v in zeros if v >= k)
            u = max(v for v in zeros if v <= m-l)
            mask = ((1 << r)-1) | ((1 << m)-(1 << u))
            gain[w] -= n
            gain[w | mask] += n
            for s in range(m):
                if (mask >> s) & 1:
                    act[s] += n
        touched = [sum(lifted[w] for w in words(m) if (w >> s) & 1)
                   for s in range(m)]
        check_differences(m, k, l, act, touched)
        cut.append([tuple(N * gain[w] - base[w]*a for w in words(m)) for a in act])
        mixed.append([tuple((N//2)*lifted[w] - base[w]*b for w in words(m))
                      for b in touched])
    return cut, mixed


def pack(m, rows):
    """Store one integer digit per inequality. The high bit records its sign."""
    q = len(rows)
    width = 2*size(m).bit_length()+3
    stride = width*q
    sign = sum(1 << (width*(a+1)-1) for a in range(q))
    masks = [sign << (stride*s) for s in range(m)]
    bias = sum(masks)
    packed = []
    for w in words(m):
        packed.append(sum(row[s][w] << (stride*s + width*a)
                          for a, row in enumerate(rows) for s in range(m)))
    split = 1 << (m-1)
    low, high = [], []
    for code in upsets(m-1):
        lo, hi = bias, 0
        while code:
            bit = code & -code
            w = bit.bit_length()-1
            lo += packed[w]
            hi += packed[w+split]
            code -= bit
        low.append(lo)
        high.append(hi)
    return low, high, masks, bias >> 1, stride


def margins(rows, family):
    return [[sum(row[w] for w in family) for row in tests] for tests in rows]


def single(xs):
    return [j+1 for j, col in enumerate(zip(*xs)) if min(col) >= 0]


def direct_check(m, rows, data):
    """Cross-check packing on every rule up to rank 4 and on samples later."""
    split = 1 << (m-1)
    sections = upsets(m-1)
    for i, j in rules(m):
        if m > 4 and (7001*i + 97*j) % 8191:
            continue
        table = sections[i] | (sections[j] << split)
        family = [w for w in words(m) if (table >> w) & 1]
        for rs, (low, high, masks, half, stride) in zip(rows, data):
            vals = margins(rs, family)
            packed = low[i] + high[j]
            assert single(vals) == [a+1 for a, z in enumerate(masks) if packed & z == z]
            adj = [[x+y for x, y in zip(row, row[1:])] for row in vals]
            tmp = packed - half
            v = tmp + (tmp >> stride)
            assert single(adj) == [a+1 for a, z in enumerate(masks[:-1]) if v & z == z]


def enumerate_all(m):
    rows = (test_rows(m), *cut_and_mixed_rows(m))
    data = [pack(m, rs) for rs in rows]
    direct_check(m, rows, data)
    (l1, h1, mask1, _, _), (l2, h2, mask2, half, k), (l3, h3, mask3, _, _) = data
    total = without_test = without_cut = without_mixed = without_adj = 0
    for i, j in rules(m):
        total += 1
        value = l1[i]+h1[j]
        for z in mask1:
            if value & z == z:
                break
        else:
            without_test += 1
        value = l2[i]+h2[j]
        for z in mask2:
            if value & z == z:
                break
        else:
            without_cut += 1
            y = value - half
            two = y + (y >> k)
            for z in mask2[:-1]:
                if two & z == z:
                    break
            else:
                without_adj += 1
        value = l3[i]+h3[j]
        for z in mask3:
            if value & z == z:
                break
        else:
            without_mixed += 1
    return total, without_test, without_cut, without_mixed, without_adj


def examples():
    cut, mixed = cut_and_mixed_rows(4)
    for mins, n, anchors in [([5, 11, 14], 29, [2, 3]), ([6, 11, 13], 30, [])]:
        f = [w for w in words(4) if any(w & a == a for a in mins)]
        assert all(a & b for a in mins for b in mins)
        assert sum(counts(4)[w] for w in f) == n
        assert single(margins(test_rows(4), f)) == []
        cuts = margins(cut, f)
        assert single(cuts) == anchors
        assert single(margins(mixed, f)) == [2, 3]
        if n == 30:
            assert cuts[2] == [1420, 940, -140, -140]
            assert cuts[10] == [-140, -140, 940, 1420]
            assert all(row[1]+row[2] >= 0 for row in cuts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    examples()
    print("m     rules   no test    no cut  no mixed  cut needs >1 and no adjacent half")
    expected = [
        (1, 0, 0, 0, 0), (3, 0, 0, 0, 0), (11, 0, 0, 0, 0),
        (80, 8, 6, 0, 0), (2645, 777, 332, 0, 0),
        (1422563, 616138, 185872, 0, 0)]
    for rank in range(1, 7):
        result = enumerate_all(rank)
        print(rank, *(f"{n:9d}" for n in result), flush=True)
        assert result == expected[rank-1]
    print("PASS")
