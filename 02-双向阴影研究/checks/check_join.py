"""Independent finite checks for the two-sided product theorem.

    python -I -B -S check_join.py

No solver, external file, or floating-point calculation is used.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb

if not __debug__:
    raise SystemExit("Assertions are needed.")


def bridges(m):
    for up in combinations(range(2*m), m):
        a = sum(1 << j for j in up)
        y = [0]
        for j in range(2*m):
            y.append(y[-1] + (1 if a >> j & 1 else -1))
        assert y[-1] == 0
        yield a, tuple(y)


def cuts(y):
    """Return activated bits and the entire path, preserving excursions."""
    m = (len(y)-1)//2
    zero = [j for j in range(m+1) if y[2*j] == 0]
    for i in range(m+1):
        a = min(j for j in zero if j >= i)
        for h in range(m+1):
            b = max(j for j in zero if j <= m-h)
            mask = ((1 << a)-1) | ((1 << m)-(1 << b))
            yield mask, tuple(abs(x) if j <= 2*a or j >= 2*b else x
                              for j, x in enumerate(y))


@lru_cache(None)
def upper_sets(n):
    if n == 0:
        return 0, 1
    return tuple(x | (y << (1 << (n-1)))
                 for x in upper_sets(n-1) for y in upper_sets(n-1)
                 if x & ~y == 0)


@lru_cache(None)
def self_dual(n):
    half = 1 << (n-1)
    ans = []
    for x in upper_sets(n-1):
        y = sum((1-(x >> j & 1)) << (half-1-j) for j in range(half))
        if x & ~y == 0:
            ans.append(x | (y << half))
    assert len(ans) == (0, 1, 2, 4, 12, 81, 2646)[n]
    return ans


def sign_tests(m):
    """All pairs of increasing self-dual rules on overlapping sides."""
    N = comb(2*m, m)
    # Pivot positions s are one-based. Each cut has a table on the sign cube.
    old = Counter()
    tables = [Counter() for _ in range((m+1)**2)]
    active = [[Counter() for _ in tables] for _ in range(m)]
    sizes = [[0]*len(tables) for _ in range(m)]
    for _, y in bridges(m):
        word = sum((t > 0) << j for j, t in enumerate(y[1::2]))
        old[word] += 1
        for r, (act, _) in enumerate(cuts(y)):
            tables[r][word | act] += 1
            for j in range(m):
                if act >> j & 1:
                    active[j][r][word] += 1
                    sizes[j][r] += 1
    tests = 0
    for s in range(max(1, m-5), min(6, m)+1):
        for f in self_dual(s):
            keep = [w for w in old if f >> (w % (1 << s)) & 1]
            for g in self_dual(m-s+1):
                yes = [w for w in keep if g >> (w >> (s-1)) & 1]
                base = sum(old[w] for w in yes)
                assert N <= 4*base <= 2*N
                for r, hist in enumerate(tables):
                    at = sizes[s-1][r]
                    cross = sum(active[s-1][r][w] for w in yes)
                    assert N*cross >= base*at
                    assert sum(hist[w] for w in yes) >= base+cross
                tests += 1
    return tests, tests*len(tables)


def path_event(rule, part):
    """Some examples inspect even heights as well as odd heights."""
    odd = part[1::2]
    if rule == 0:
        score = sum(1 if x > 0 else -1 for x in odd)
    elif rule == 1:
        score = sum(odd)
    elif rule == 2:
        score = sum((i+1)*x for i, x in enumerate(part))
    else:
        score = max(part)+min(part)
    return int(score > 0 if score else odd[-1] > 0)


def direct_counts(m, accepted):
    """Literal definition, testing every B against a closest accepted A."""
    out = [[0]*(m+1) for _ in range(m+1)]
    for b in range(1 << (2*m)):
        size = b.bit_count()
        dist = m-max((a & b).bit_count() for a in accepted)
        for k in range(dist, m+1):
            l = size-m+k
            if 0 <= l <= m:
                out[k][l] += 1
    return out


def path_tests(m):
    all_paths = list(bridges(m))
    N = len(all_paths)
    tests = height_only = strict = 0
    for s in range(1, m+1):
        t = 2*s-1
        block = {a for a, y in all_paths if y[t] > 0}
        bd = direct_counts(m, block)
        for l in range(4):
            for r in range(4):
                @lru_cache(None)
                def f(y):
                    return (path_event(l, y[:t+1]) and
                            path_event(r, y[:t-1:-1]))

                accepted = {a for a, y in all_paths if f(y)}
                assert N <= 4*len(accepted) <= 2*N
                assert not any(((1 << (2*m))-1-a) in accepted for a in accepted)
                seen = {}
                for a, y in all_paths:
                    seen.setdefault(tuple(i > 0 for i in y[1::2]), set()).add(f(y))
                height_only += any(len(z) > 1 for z in seen.values())
                def small(y):
                    # Keep only accepted paths with at least one positive side.
                    return int(f(y) and (min(y[1:t+1:2]) > 0 or min(y[t::2]) > 0))

                kept = {a for a, y in all_paths if small(y)}
                strict += kept < accepted
                gd = direct_counts(m, accepted)
                kd = direct_counts(m, kept)
                for k in range(m+1):
                    for h in range(m+1):
                        assert N*gd[k][h] >= 2*len(accepted)*bd[k][h]
                        assert N*kd[k][h] >= 2*len(kept)*bd[k][h]
                fg = [0]*(m+1)**2
                fk = [0]*len(fg)
                act = [0]*len(fg)
                joint = [0]*len(fg)
                for _, y in all_paths:
                    for j, (mask, z) in enumerate(cuts(y)):
                        u = mask >> (s-1) & 1
                        fg[j] += f(z)
                        fk[j] += small(z)
                        act[j] += u
                        joint[j] += u*f(y)
                for count, thin, num, both in zip(fg, fk, act, joint):
                    assert count >= len(accepted)+both
                    assert thin >= len(kept)+both
                    assert N*both >= num*len(accepted)
                tests += 1
    return tests, height_only, strict, tests*(m+1)**2


def first_hits(limit):
    """Count completions at an equal-height step of the outer coupling."""
    tests = 0
    for u in range(1, limit+1):
        stop = 2*u

        @lru_cache(None)
        def count(t, height, avoid):
            if t == stop:
                return int(height == 0)
            if height == 0 and t >= avoid:
                return 0
            if height > stop-t:
                return 0
            # Height absolute value. There are two choices out of zero.
            return count(t+1, height+1, avoid)+count(t+1, abs(height-1), avoid)

        for i in range(1, u+1):
            for t in range(stop):
                for h in range(1 if t % 2 else 2, stop-t+1, 2):
                    base = count(t, h, 2*i)
                    high = count(t, h, 0)
                    if base == 0 or high == 0:
                        continue
                    assert count(t+1, h+1, 0)*base >= count(t+1, h+1, 2*i)*high
                    tests += 1
        count.cache_clear()
    return tests


if __name__ == "__main__":
    out = [sign_tests(m) for m in range(1, 8)]
    print("sign products and all cut rows", *map(sum, zip(*out)))
    out = [path_tests(m) for m in range(1, 6)]
    print("path products, height-sensitive, strict thinnings, rows per test",
          *map(sum, zip(*out)))
    print("first-hit transition checks to size 32", first_hits(32))
    print("PASS")
