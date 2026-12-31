"""Small direct enumeration for the count identities of the addendum."""
from collections import Counter
from itertools import combinations

from check_three_blocks import B, W, mask, outer, require, single_hits


def walks(m):
    for tup in combinations(range(2 * m), m):
        good = set(tup)
        y = x = 0
        zero = [0]
        for t in range(2 * m):
            y += 1 if t in good else -1
            if t % 2 == 0 and y > 0:
                x |= 1 << (t // 2)
            if y == 0:
                zero.append((t + 1) // 2)
        left = [min(a for a in zero if a >= i) for i in range(m + 1)]
        right = [m - max(a for a in zero if m - a >= h) for h in range(m + 1)]
        yield x, left, right


def check(p, b, c):
    m = p + b + c
    q = p + b + 1
    items = list(walks(m))
    require(len(items) == B(m))
    total = 0
    left_hits = [single_hits(x, m, p) for x in range(1 << m)]
    right_hits = [single_hits(int(format(x, f'0{m}b')[::-1], 2), m, c) for x in range(1 << m)]
    for i in range(q):
        for h in range(b + c + 1):
            if not 0 < i + h < m:
                continue
            total += 1
            before = Counter()
            after = Counter()
            activations = [0] * m
            for x, left, right in items:
                r, s = left[i], right[h]
                ends = mask(r) | mask(s) << (m - s)
                for j in range(p, q + 1):
                    activations[j - 1] += (ends >> (j - 1)) & 1
                if r >= p or s >= c:
                    before[x] += 1
                    after[x | ends] += 1
            predicted = Counter()
            inactive = [0] * m
            missing_event = 0
            for r in range(q):
                for s in range(min(m - r, b + c + 1)):
                    count = outer(r, i) * outer(s, h)
                    n = m - r - s
                    for j in range(max(p, r + 1), min(q, m - s) + 1):
                        inactive[j - 1] += count * B(n)
                    if r < p and s < c:
                        missing_event += count * B(n)
                    else:
                        for y in range(1 << n):
                            x = mask(r) | y << r | mask(s) << (m - s)
                            predicted[x] += count * W(n, y)
            require(sum(before.values()) + missing_event == B(m))
            require(all(inactive[j] + activations[j] == B(m) for j in range(p - 1, q)))
            for x in range(1 << m):
                bound = (W(m, x) if i >= p or h >= c
                         else max(left_hits[x][i], right_hits[x][h]))
                require(bound <= before[x], p, b, c, i, h, x)
                if not i or not h:
                    require(bound == before[x])
                if x & mask(q) != mask(q) and x >> (p - 1) != mask(m - p + 1):
                    require(predicted[x] == after[x], p, b, c, i, h, x)
    return total


if __name__ == '__main__':
    trials = [(2, 2, 2), (2, 2, 3), (2, 3, 2), (3, 2, 2), (3, 2, 3)]
    print('Direct cut checks', sum(check(*v) for v in trials))
    print('PASS')
