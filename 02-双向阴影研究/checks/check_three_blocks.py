"""Three-block addendum. Python 3.10+, standard library only.

Needs check_small_deficit.py in this directory (or the parent directory)
and three-block-weights.json alongside this file. No optimizer is used.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import accumulate
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
if not (HERE / "check_small_deficit.py").is_file():
    sys.path.insert(0, str(HERE.parent))
import check_small_deficit as S

Q = 10**6
B, C, W = S.B, S.C, S.multiplicity
require = S.require


def threshold(m):
    return min(255, 32 * (m - 10) - 1)


def mask(n):
    return (1 << n) - 1


@cache
def bound(n, k):
    """Small refinements of the downset bound by a largest member."""
    a = S.bound(n, k)
    if k == 0 or k >= 1 << n or a <= S.HALF or not 6 <= n <= 10:
        return a
    b = k.bit_length() - 1
    # No b-set in the downset.
    best = S.value(S.moved(n, b - 1), k)
    # If there is a b-set X, first reserve its entire subcube.
    weights = [W(n, y) for y in range(1 << n)]
    for x in range(1 << n):
        if x.bit_count() != b:
            continue
        sub = sum(t for y, t in enumerate(weights) if y & x == y)
        other = sorted((t for y, t in enumerate(weights)
                        if y & x != y and y.bit_count() <= b), reverse=True)
        best = max(best, sub + sum(other[:k - (1 << b)]))
    return min(a, Fraction(best, B(n)))


@cache
def interval(n, u, d, alpha, cap):
    if alpha > S.HALF:
        return False
    if alpha * (n + 1) <= 1 or alpha + bound(n, cap) <= S.HALF:
        return True
    return all(S.compare(n, u, d, alpha, cap, h)
               for h in range(1, n + u + d + 1))


def one_orientation(p, b, c, D, upper):
    """Returns a sufficient bound on the left rejection count at p."""
    for a in range(b + 1):
        r = p + a
        n = b + c - a
        for k in range(1 << (b - a), (upper >> a) + 1):
            alpha = max(bound(n - s, k >> s) for s in range(min(c, k.bit_length())))
            if not all(interval(r - d - u, u, d, alpha, (D // k) >> (d + u))
                       for d in range(a + 1) for u in range(p)):
                # From here on only |K_p| < 2^a k is certified.
                upper = (k << a) - 1
                break
    return upper


def ordinary(p, b, c, D):
    limit = one_orientation(p, b, c, D, D)
    if limit == D:
        return 0
    need = D + (1 << b) - limit - 1
    require(one_orientation(c, b, p, D, need) == need, p, b, c, limit, need)
    return 1


def words(p, b, c, rem):
    """Forced omissions and candidate extra words meeting all three blocks."""
    m = p + b + c
    A, G, R = mask(p), mask(b) << p, mask(c) << (p + b)
    blocks = (A, G, R)
    prefix = mask(p + b + 1)
    suffix = mask(m) ^ mask(p - 1)
    forced, extra = set(), set()
    for x in blocks:
        free = mask(m) ^ x
        t = free
        while True:
            z = x | t
            if any(not (z & y) for y in blocks):
                forced.add(z)
            elif (z & A == A or z & R == R) and z & prefix != prefix and z & suffix != suffix:
                # Count all subwords meeting the three blocks, minus those
                # which meet them without containing any block in full.
                all_three = partial = 1
                for y in blocks:
                    options = mask((z & y).bit_count())
                    all_three *= options
                    partial *= options - int(z & y == y)
                if all_three - partial <= rem:
                    extra.add(z)
            if not t:
                break
            t = (t - 1) & free
    d0 = (1 << p) + (1 << b) + (1 << c) - 3
    require(len(forced) == 2 * d0, p, b, c)
    require(all((mask(m) ^ w) in forced for w in forced), p, b, c)
    return sorted(forced), sorted(extra)


@cache
def outer(n, i):
    """Count of size-n outer pieces ending at the first return >= i."""
    if not i:
        return int(n == 0)
    return S.N(n, n - i + 1) if i <= n else 0


@cache
def tail_word(n, i, x):
    """Count with fixed word x and with last excursion of size >= n-i+1."""
    if not i:
        return int(n == 0)
    bit = (x >> (n - 1)) & 1
    a = 1
    while a < n and ((x >> (n - 1 - a)) & 1) == bit:
        a += 1
    return W(n - a, x & mask(n - a)) * sum(
        C(a - j) * C(j - 1) for j in range(n - i + 1, a + 1)
    )


def single_hits(z, m, p):
    """Counts of original word z with R_i >= p for i=0,...,p-1."""
    raw = W(m, z)
    return [raw - sum(tail_word(r, i, z & mask(r)) * W(m - r, z >> r)
                      for r in range(i, p)) for i in range(p)]


def partial_sums(costs, rem):
    top = sorted((t for t in costs if t > 0), reverse=True)[:rem]
    return list(accumulate(top + [0] * (rem - len(top)), initial=0))


def forced_counts(p, b, c, mandatory, extra):
    """Tables of middle-bridge counts at each pair of cut boundaries."""
    m, q = p + b + c, p + b + 1
    tab = {}
    for r in range(q):
        for s in range(min(m - r, b + c + 1)):
            if r < p and s < c:
                continue
            ends = mask(r) | (mask(s) << (m - s))
            n = m - r - s
            fixed = sum(W(n, (x >> r) & mask(n)) for x in mandatory if x & ends == ends)
            others = [(j, W(n, (x >> r) & mask(n))) for j, x in enumerate(extra)
                      if x & ends == ends]
            tab[r, s] = fixed, others
    return tab


def three_blocks(p, b, c, rem, certificates):
    m, q = p + b + c, p + b + 1
    compulsory, extra = words(p, b, c, rem)
    all_words = compulsory + extra
    earlier = [W(m, z) for z in all_words]
    j0 = len(compulsory)
    gamma2 = B(m) - sum(earlier[:j0])
    require(gamma2 > 0)
    first = 0
    for lo, hi, *z in certificates:
        require(all(type(x) is int for x in [lo, hi, *z]), p, b, c)
        require(first == lo <= hi <= rem and min(z) >= 0 and len(z) == b + 2)
        require(2 * B(m) * sum(z) >= Q * gamma2, p, b, c, lo, hi)
        first = hi + 1
    require(first == rem + 1)
    left = [single_hits(w, m, p) for w in all_words]
    right = [single_hits(int(format(w, f"0{m}b")[::-1], 2), m, c) for w in all_words]
    sub = forced_counts(p, b, c, compulsory, extra)
    side = [int(z & mask(p) != mask(p)) for z in extra]
    cuts = 0
    for i in range(q):
        for h in range(b + c + 1):
            if i + h == 0 or i + h >= m:
                continue
            event = B(m)
            act = [B(m)] * (b + 2)
            mandatory_fail = 0
            after = [0] * len(extra)
            for r in range(i, q):
                first_count = outer(r, i)
                if not first_count:
                    continue
                for s in range(h, min(m - r, b + c + 1)):
                    prod = first_count * outer(s, h)
                    if not prod:
                        continue
                    cnt = prod * B(m - r - s)
                    for j in range(max(p, r + 1), min(q, m - s) + 1):
                        act[j - p] -= cnt
                    if r < p and s < c:
                        event -= cnt
                    else:
                        fixed, others = sub[r, s]
                        mandatory_fail += prod * fixed
                        for index, wt in others:
                            after[index] += prod * wt
            require(0 <= min(act) <= max(act) <= event <= B(m))
            if i >= p or h >= c:
                hits = earlier
            else:
                hits = [max(l[i], r[h]) for l, r in zip(left, right)]
            base2 = event + sum(hits[:j0]) - 2 * mandatory_fail
            costs = [[], []]
            for j, val in enumerate(after):
                costs[side[j]].append(val - hits[j + j0])
            a, t = (partial_sums(group, rem) for group in costs)
            for lo, hi, *z in certificates:
                max_loss = max(a[k] + t[rem - k] for k in range(lo, hi + 1))
                gain2 = max(0, base2 - 2 * max_loss)
                cost2 = 2 * sum(v * w for v, w in zip(act, z))
                require(cost2 <= Q * gain2, p, b, c, i, h, lo, hi, cost2, gain2)
            cuts += 1
    return cuts


def main():
    rows = json.loads((HERE / 'three-block-weights.json').read_text(encoding='utf-8'))
    data = {(p, b, c): z for p, b, c, z in rows}
    require(len(data) == len(rows))
    for m in range(14, 20):
        D = threshold(m)
        count = Counter()
        for p in range(2, m // 2 + 1):
            for b in range(2, D.bit_length()):
                c = m - p - b
                if c < p:
                    continue
                count['ordinary'] += 1
                count['reversed'] += ordinary(p, b, c, D)
                rem = D + 3 - (1 << p) - (1 << b) - (1 << c)
                if rem < 0:
                    continue
                certs = data.pop((p, b, c))
                count['three'] += 1
                count['vectors'] += len(certs)
                count['cuts'] += three_blocks(p, b, c, rem, certs)
                count['splits'] += rem + 1
        print(m, D, dict(count), flush=True)
    require(not data)
    print('PASS')


if __name__ == '__main__':
    main()
