"""Exact auxiliary checks for seven-deficit.tex. Use standard Python without -O."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations
from math import comb

if not __debug__:
    raise SystemExit("Enable assertions.")

stats = Counter()
half = Q(1, 2)


def mask(n):
    return (1 << n)-1


@lru_cache(None)
def counts(n, t=0):
    """Enumerate unit-step low walks, optionally imposing R_t = n."""
    words = Counter()
    for ups in combinations(range(1, 2*n+1), n):
        z = w = 0
        for s in range(1, 2*n+1):
            z += 1 if s in ups else -1
            if z == 0 and t and 2*t <= s < 2*n:
                break
            if s % 2 and z > 0:
                w |= 1 << (s//2)
        else:
            words[w] += 1
    return words


def cat(n):
    return comb(2*n, n)//(n+1)


def verify_counts():
    for n in range(1,8):
        for w, mass in counts(n).items():
            changes = [0]+[i for i in range(1,n) if (w>>i ^ w>>(i-1))&1]+[n]
            run_count = 1
            for left,right in zip(changes,changes[1:]):
                run_count *= cat(right-left)
            assert run_count == mass
            if w not in (0, mask(n)):
                assert mass <= cat(n-1)
            stats["word counts"] += 1


def ideals(a):
    """Rejection downsets on a+2 bits. The final two bits form the gap."""
    base = {s << a for s in range(4)}
    candidates = [w for w in range(1 << (a+2))
                  if w & mask(a) and (w & mask(a)) != mask(a)
                  and w.bit_count() <= 2]
    for e in range(4):
        for extra in combinations(candidates,e):
            J = base | set(extra)
            if all((w ^ (1<<t)) in J for w in extra
                   for t in range(a+2) if (w>>t)&1):
                yield J


def charges(c):
    if c == 2:
        return (Q(3,7), Q(7,20), Q(1,3))
    return tuple(Q(3-a,c+3-a) for a in range(3))


def check_left(c):
    """Use reversed left ideals, hence c end bits followed by the two gap bits."""
    for K in ideals(c):
        if c == 2 and len(K) > 5:
            continue
        for a, alpha in enumerate(charges(c)):
            for s in range(c):
                n = c+2-a-s
                forced = mask(s) | (mask(c+2) ^ mask(c+2-a))
                failures = sum(num for w,num in counts(n).items()
                               if (forced | (w<<s)) in K)
                assert Q(failures,comb(2*n,n)) <= alpha
                stats["left failure bounds"] += 1


def right_data(p, J):
    M, gains, overlaps = {}, {}, {}
    for r in range(p,p+3):
        suffix = mask(p+2)^mask(r)
        reject = {w for w in range(1<<r) if (w|suffix) in J}
        assert not any((mask(r)^w) in reject for w in reject)
        for u in range(p):
            n = r-u
            bad = sum(num for w,num in counts(n).items()
                      if (mask(u) | (w<<u)) in reject)
            gains[r,u] = half-Q(bad,comb(2*n,n))
        for t in range(1,r+1):
            rows = counts(r,t)
            mass = sum(num for w,num in rows.items()
                       if w not in reject and (mask(r)^w) not in reject)
            overlaps[r,t] = Q(mass,sum(rows.values()))
            stats["overlap probabilities"] += 1
        M[r] = max(overlaps[r,t] for t in range(1,r+1))
        assert M[r] <= Q(p-1,p+1)
        assert overlaps[r,r] == 2*gains[r,0]
    return M, gains, overlaps


def check_tables(J, M, gains, B):
    extra3 = mask(4)^mask(3)
    k3 = (int((1 | extra3) in J), int((2 | extra3) in J))
    expected = {
        (0,0): (Q(3,20), Q(1,4), Q(3,10)),
        (1,0): (Q(1,20), 0, Q(1,10)),
        (0,1): (Q(1,10), Q(1,4), Q(1,4)),
    }
    assert (gains[3,0], B[3,2], M[3]) == expected[k3]
    k4 = (int(1 in J),int(2 in J))
    expected = {
        (0,0): (Q(2,9), Q(4,15), Q(1,7), Q(1,7)),
        (0,1): (Q(2,9), Q(1,5), Q(1,14), Q(4,35)),
        (1,0): (0, Q(1,15), Q(1,35), Q(1,14)),
        (1,1): (0, 0, Q(1,70), Q(3,70)),
    }
    r2, r3, low, high = expected[k4]
    assert B[4,2] == r2 and B[4,3] <= r3 and low <= gains[4,0] <= high
    assert gains[3,1] >= Q(1,6) and gains[4,1] >= Q(1,10)
    stats["small table columns"] += 2


@lru_cache(None)
def cut_counts(n):
    """Unconditioned joint counts of (R_i,V) by enumerating all low bridges."""
    table = Counter()
    for ups in combinations(range(1, 2*n+1), n):
        z = 0
        zeros = [0]
        for s in range(1,2*n+1):
            z += 1 if s in ups else -1
            if z == 0:
                zeros.append(s//2)
        for i in (0,1):
            u = next(t for t in zeros if t >= i)
            for h in range(1,n-1):
                v = max(t for t in zeros if t <= n-h)
                if u < 2 <= v < 5:
                    table[i,h,u,v] += 1
    return table


def check_right(p):
    for J in ideals(p):
        M, gains, B = right_data(p,J)
        stats["right ideals"] += 1
        if p == 2:
            check_tables(J, M, gains, B)
        for c in range(p,7):
            m = p+c+2
            alpha = charges(c)
            tau = {v:max(alpha[r-p]*M[r] for r in range(v,p+3))
                   for v in range(p,p+3)}
            assert half-Q(7,4*m-2) >= tau[p] >= tau[p+1] >= tau[p+2] >= 0
            for (r,u), gain in gains.items():
                if gain < tau[r]:
                    assert (p,c,r,u) == (2,2,4,0)
                    assert tau[r] - gain <= Q(1,378)
                    stats["exceptions before averaging"] += 1
                stats["right point comparisons"] += 1
            if p == c == 2:
                table = cut_counts(6)
                for h, ratio in ((1, Q(3,7)),(2,Q(9,35))):
                    assert Q(table[0,h,0,2],table[0,h,0,4]) == ratio
                for i in (0,1):
                    for h in range(1,5):
                        balance = sum(table[i,h,u,v]*(gains[v,u]-tau[v])
                                      for u in range(2) for v in range(2,5))
                        assert balance >= 0
                        stats["rank-six averages"] += 1


def check_numerical():
    for p in range(3,4097):
        assert Q(3*(p-1),(p+1)*(p+3)) <= Q(4,15)
        assert Q(2*(p-1),(p+1)*(p+2)) <= Q(1,5)
        assert Q(p-1,(p+1)**2) <= Q(1,8)
        if p >= 4:
            r = p+1
            assert half-Q(1,r+1)-Q(1,2*r-1) >= Q(2,9)
            r += 1
            bound = Q(1,r+1)+Q(1,2*r-1)+Q(7*r,(4*r-2)*(4*r-6))
            assert half-bound >= Q(4,25)
        stats["parameter checks"] += 1


if __name__ == "__main__":
    verify_counts()
    for p in range(2,6):
        check_left(p)
        check_right(p)
    check_numerical()
    assert stats["exceptions before averaging"] == 1
    print(dict(stats))
    print("All rational checks passed.")
