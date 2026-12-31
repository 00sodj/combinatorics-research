"""Exact seven-position example for join-averages.tex.

Standard library. Run with python -I -S -B check_join_averages.py
"""
from itertools import combinations
from math import comb

if not __debug__:
    raise SystemExit("Enable assertions.")


def words(*positions):
    return sum(1 << (j-1) for j in positions)


def contains(x, b):
    return x & b == b


def positive_positions(a, m):
    z = 0
    w = 0
    zeros = [0]
    for j in range(2*m):
        z += 1 if a >> j & 1 else -1
        if j % 2 == 0:
            w |= (z > 0) << (j//2)
        elif z == 0:
            zeros.append(j//2+1)
    assert z == 0
    return w, zeros


def bridges(m):
    for up in combinations(range(2*m), m):
        a = sum(1 << j for j in up)
        yield a, *positive_positions(a, m)


variant = 1


def left(w):
    if variant == 2:
        return bool((w & 3) and (w & 12))
    return contains(w, words(1, 3)) or contains(w, words(2, 4))


def right(w):
    if variant == 2:
        return bool((w & 96) and (w & 24))
    return contains(w, words(5, 7)) or contains(w, words(4, 6))


def product(w):
    return left(w) and right(w)


def rule(w):
    return product(w) and bool((w & 1) or contains(w, words(5, 6, 7)))


def block(w):
    return bool(w & 8)


def profiles():
    rows = []
    for j in range(4):
        high = low = 0
        for _, w, _ in bridges(j):
            high += left(w | (16-(1 << j)))
            low += left(w)
        rows.append((comb(2*j, j), high, low))
    assert rows == [(1, 1, 0), (2, 2, 0), (6, 4, 0),
                    (20, 11, 6) if variant == 1 else (20, 13, 8)]
    for n, u, v in rows:
        for m, a, b in rows:
            assert u*a+v*b <= min(u*m, a*n)
    print("Profile (total, positive, negative)", rows)


def structure():
    accepted = [w for w in range(128) if rule(w)]
    for w in range(128):
        assert left(w) == rule(w | words(5, 6, 7))
        assert right(w) == rule(w | words(1, 2, 3))
        assert all(not rule(w) or rule(w | (1 << j)) for j in range(7))
        assert left(w) == right(int(f"{w:07b}"[::-1], 2))
    assert len(accepted) == (21 if variant == 1 else 33)
    assert all(v & w for v in accepted for w in accepted)
    assert product(85) and product(42)
    for s in range(1, 8):
        prefix, suffix = (1 << s)-1, 128-(1 << (s-1))
        assert any(not (v & w & prefix) or not (v & w & suffix)
                   for v in accepted for w in accepted)
    a, b, c = words(1, 3, 5, 7), words(2, 4, 5, 6, 7), words(1, 2, 3, 4, 6)
    assert all(rule(w) for w in (a, b, c))
    assert a & b == words(5, 7) and a & c == words(1, 3)
    print("Accepted words", len(accepted), "old criterion fails at all 7 joins")


def costs(predicate):
    """For every B compute min_A |A minus B| by two subset transforms."""
    n = 1 << 14
    contained = bytearray(n)
    for a, w, _ in bridges(7):
        if predicate(w):
            contained[a] = 1
    size = sum(contained)
    for b in reversed(range(n)):
        if contained[b]:
            rest = b
            while rest:
                bit = rest & -rest
                contained[b-bit] = 1
                rest -= bit
    # Any candidate intersection C must be contained in both an A and B.
    best = bytearray(n)
    table = [[0]*8 for _ in range(8)]
    for b in range(n):
        if contained[b]:
            best[b] = b.bit_count()
        else:
            rest = b
            while rest:
                bit = rest & -rest
                best[b] = max(best[b], best[b-bit])
                rest -= bit
        for k in range(7-best[b], 8):
            l = b.bit_count()-7+k
            if 0 <= l <= 7:
                table[k][l] += 1
    return size, table


def cuts(predicate):
    initial = 0
    gain = [0]*64
    activation = [0]*64
    for _, w, zero in bridges(7):
        initial += predicate(w)
        masks = [(1 << min(v for v in zero if v >= i))-1 for i in range(8)]
        tails = [128-(1 << max(v for v in zero if v <= 7-h)) for h in range(8)]
        for i, x in enumerate(masks):
            for h, y in enumerate(tails):
                if (x | y) & 8:
                    activation[8*i+h] += 1
                    gain[8*i+h] += predicate(w | x | y)-predicate(w)
    return [comb(14, 7)*x-initial*y for x, y in zip(gain, activation)]



def profile_at(s, reverse=False):
    # On a left side of size s, replace every off-side sign by one.
    result = []
    for j in range(s):
        high = low = 0
        for _, w, _ in bridges(j):
            forcer = 128-(1 << s)
            up = w | (128-(1 << j))
            down = w | forcer
            if reverse:
                up = int(f"{up:07b}"[::-1], 2)
                down = int(f"{down:07b}"[::-1], 2)
            high += rule(up)
            low += rule(down)
        result.append((comb(2*j, j), high, low))
    return result


def direct_at(s):
    L,R=profile_at(s),profile_at(8-s,True)
    for j,(n,u,_) in enumerate(L):
        for k,(m,v,_) in enumerate(R):
            sumf=0
            for _,x,_ in bridges(j):
                for _,y,_ in bridges(k):
                    outer=x|int(f"{y:07b}"[::-1],2)
                    both=outer|((1<<(7-k))-(1<<j))
                    sumf+=rule(outer)+rule(both)
            if sumf>min(m*u,n*v):
                return False
    return True


if __name__ == "__main__":
    bsize, base = costs(block)
    assert bsize == 1716
    for variant in (1, 2):
        print("Example", variant)
        profiles()
        structure()
        sep = []
        pair = []
        for s in range(1, 8):
            L = profile_at(s, False)
            R = profile_at(8-s, True)
            if all(u+v <= n for n, u, v in L+R):
                sep.append(s)
            if all(u*a+v*b <= min(u*m, a*n)
                   for n, u, v in L for m, a, b in R):
                pair.append(s)
        assert sep == ([4] if variant == 1 else [])
        assert pair == ([4, 5] if variant == 1 else [4])
        direct = [s for s in range(1, 8) if direct_at(s)]
        assert direct == ([3, 4, 5] if variant == 1 else [4])
        print("Separate tests", sep, "paired tests", pair, "direct tests", direct)
        for fn in (product, rule):
            size, data = costs(fn)
            slack = [bsize*data[k][l]-size*base[k][l] for k in range(8) for l in range(8)]
            gains = cuts(fn)
            assert slack[0] == gains[0] == 0
            assert min(slack[1:]+gains[1:]) > 0
            if fn is rule:
                assert size == (942 if variant == 1 else 1052)
            print(fn.__name__, "size", size, "mixed rows", len(slack),
                  "strict", sum(x > 0 for x in slack), "activated cut rows", len(gains),
                  "strict", sum(x > 0 for x in gains))
    print("PASS")
