"""Integer checks for Adding two signs in a common comparison.

Run python -I -B -S check_pair.py. No packages or sibling files required.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb

if not __debug__:
    raise SystemExit("Please leave assertions enabled.")


def N(n):
    return comb(2*n, n)


def bridges(m):
    """Independent literal walks, compressed only after reading their signs."""
    paths = Counter()
    for positive in combinations(range(2*m), m):
        positive = set(positive)
        z = word = 0
        zeros = [0]
        for j in range(2*m):
            z += 1 if j in positive else -1
            if j % 2 == 0 and z > 0:
                word |= 1 << (j//2)
            if z == 0:
                zeros.append((j+1)//2)
        paths[tuple(zeros), word] += 1
    assert sum(paths.values()) == N(m)
    return paths


@lru_cache(None)
def cuts(m):
    nc = (m+1)**2
    post = [[0]*(1 << m) for _ in range(nc)]
    active = [[0]*nc for _ in range(m)]
    for (zs, word), mult in bridges(m).items():
        for i in range(m+1):
            r = next(v for v in zs if v >= i)
            left = word | ((1 << r)-1)
            for h in range(m+1):
                v = next(v for v in reversed(zs) if v <= m-h)
                idx = i*(m+1)+h
                post[idx][left | ((1 << m)-(1 << v))] += mult
                for t in range(m):
                    if t < r or t >= v:
                        active[t][idx] += mult
    assert all(sum(row) == N(m) for row in post)
    return post, active


def tables(n):
    """All increasing Boolean functions in truth-table form."""
    rules = [0, 1]
    for j in range(n):
        rules = [lo | (hi << (1 << j)) for lo in rules for hi in rules
                 if lo & ~hi == 0]
    assert len(rules) == (2, 3, 6, 20, 168, 7581)[n]
    return rules


def accepted(f, n):
    return [w for w in range(1 << n) if f >> w & 1]


def tail_tests(n):
    """Verify the stated one-position sufficient bounds and search all marks.

    All masses below have denominator N(n). For each mark, capacity is
    the largest integral numerator of eta satisfying the asymmetric tests.
    """
    post, active = cuts(n)
    size = N(n)
    full = (1 << n)-1
    out = {}
    direct = 0
    for a in tables(n):
        wins = accepted(a, n)
        alpha = sum(post[0][w] for w in wins)
        tau = sum(post[0][w] for w in wins if not (a >> (full-w) & 1))
        assert tau <= min(alpha, size-alpha)
        if tau == 0:
            out[a] = (alpha, tau, None, [0]*len(post))
            continue
        gains = [sum(row[w] for w in wins)-alpha for row in post]
        cap = [min(delta*size*(1 if idx <= n else 3)//row[idx]
                   for idx, delta in enumerate(gains) if row[idx])
               for row in active]
        p = max(t for t in range(1, n+1) if (1 << n)-(1 << (t-1)) in wins)
        q = min(t for t in range(1, n+1) if (1 << t)-1 in wins)
        for s in range(1, n+1):
            if (1 << (s-1)) in wins or all(w >> (s-1) & 1 for w in wins):
                assert cap[s-1] >= tau
        for s in range(2, min(p, q)+1):
            J = sum(post[0][w] for w in range(1 << n)
                    if not (w >> (s-1) & 1) and not (a >> w & 1))
            B = min([3*active[-1][s*(n+1)]//2] +
                    [active[-1][j*(n+1)]*size//active[s-1][j*(n+1)]
                     for j in range(1, s)])
            assert B >= active[-1][s*(n+1)]
            assert J*2 >= size-alpha
            assert cap[s-1] >= min(J, B)
            direct += 1
        assert max(cap[:2]) >= min(tau, size//(n+1))
        # An additional finite observation, not assumed by the theorem.
        assert max(cap) >= tau
        out[a] = (alpha, tau, cap.index(max(cap)), gains)
    return out, direct


def coupling_tests(n):
    m = n+2
    _, big = cuts(m)
    _, small = cuts(n)
    tests = 0
    for t in range(n):
        C = N(m)-big[t+2][2*(m+1)]
        for h in range(n+1):
            assert (big[t+2][h]-big[1][h])*N(n) <= C*small[t][h]
            tests += 1
            for i in range(2, m+1):
                idle_m = N(m)-big[t+2][i*(m+1)+h]
                idle_n = N(n)-small[t][(i-2)*(n+1)+h]
                assert idle_m*N(n) >= C*idle_n
                tests += 1
    return tests


def extension_tests(n, info):
    """Exhaustively enumerate every rule with latest first positive 2."""
    m, full = n+2, (1 << n)-1
    total = N(m)
    post, active = cuts(m)
    c2 = 2*(m+1)
    rules = tables(n)
    dual = {b: sum(1 << x for x in range(1 << n)
                   if not (b >> (full-x) & 1)) for b in rules}
    contrib = {}
    for f in rules:
        for k in (1, 2, 3):
            idxs = [(x << 2)+k for x in accepted(f, n)]
            contrib[f, k] = [sum(row[w] for w in idxs) for row in post]
    neg = pos = strong = 0
    _, short = cuts(n)
    for a in rules[1:]:
        part_a = contrib[a, 3]
        alpha, tau, best, da = info[a]
        smaller = [b for b in rules if b & ~a == 0]
        for b in smaller:
            part_b = contrib[b, 1]
            for c in smaller[1:]:
                if c & ~dual[b]:
                    continue
                part_c = contrib[c, 2]
                e = part_b[0]+part_c[0]-contrib[a, 2][0]
                assert e*(n+1) <= (2*n+1)*tau
                assert e*(n+1) <= (2*n+1)*alpha-n*da[n+1]
                base = part_a[0]+part_b[0]+part_c[0]
                val2 = part_a[c2]+part_b[c2]+part_c[c2]
                assert val2 == 2*(base-e)
                assert val2*N(n) >= total*alpha
                assert (val2 >= 2*base) == (e <= 0)
                if e <= 0:
                    extra, den, tail = 0, 1, active[1]
                    neg += 1
                else:
                    extra = 2*e*total
                    mark = best
                    if e > tau:
                        db, dc = info[b][-1], info[c][-1]
                        for mark, row in enumerate(short):
                            if any(3*d*N(n) < e*r for d, r in zip(da, row)):
                                continue
                            if any((2*da[j]+db[j]+min(db[j], dc[j]))*N(n)
                                   < 2*e*row[j] for j in range(n+1)):
                                continue
                            break
                        else:
                            raise AssertionError((n, a, b, c, e, tau))
                        strong += 1
                    tail = active[mark+2]
                    den = total-tail[c2]
                    assert extra <= base*den
                    pos += 1
                for va, vb, vc, p2, pt in zip(part_a, part_b, part_c,
                                                active[1], tail):
                    slack = (va+vb+vc-base)*total-base*p2
                    assert slack*den >= extra*(pt-p2)
    assert neg+pos == (0, 5, 41, 1155, 311610)[n]
    return neg, pos, strong, (neg+pos)*len(post)


def successive_pairs(kmax):
    first = [w for w in range(8) if w.bit_count() >= 2]
    weights = {1: Fraction(1, 2)}
    tests = 0
    for k in range(kmax+1):
        m = 2*k+3
        post, active = cuts(m)
        good = [w for w in range(1 << m) if w >> (2*k) in first
                and all(w >> (2*j) & 3 for j in range(k))]
        count = sum(post[0][w] for w in good)
        gamma = Fraction(count, N(m))
        if k:
            e = count-sum(post[0][w] for w in good if w & 2)
            weights = {s+2: 2*e*old/(N(m)-active[s+2][2*(m+1)])
                        for s, old in prior.items()}
            weights[1] = gamma-sum(weights.values())
        assert sum(weights.values()) == gamma
        assert all(wt >= 0 for wt in weights.values())
        for idx, row in enumerate(post):
            gain = sum(row[w] for w in good)-count
            assert gain >= sum(wt*active[s][idx] for s, wt in weights.items())
            tests += 1
        prior = {s: wt/gamma for s, wt in weights.items()}
    return tests


if __name__ == "__main__":
    counts = Counter()
    for n in range(1, 6):
        info, direct = tail_tests(n)
        counts["nonconstant tail rules"] += len(info)-2
        counts["explicit numerical criteria"] += direct
        if n <= 4:
            neg, pos, strong, tests = extension_tests(n, info)
            counts["eta <= 0"] += neg
            counts["eta > 0"] += pos
            counts["eta > tau"] += strong
            counts["full extension cuts"] += tests
    for n in range(1, 8):
        counts["coupling inequalities"] += coupling_tests(n)
    counts["recursive cuts"] = successive_pairs(3)
    for label, value in counts.items():
        print(label, value)
    print("PASS")
