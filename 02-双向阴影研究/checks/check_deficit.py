"""Exact checks for near-maximum.tex.  Python 3.10+, standard library."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb

if not __debug__:
    raise SystemExit("Enable assertions.")
half = Q(1, 2)


def walks(m):
    """Generate honest walks.  Store word, excursion blocks and zero times."""
    for I in combinations(range(2*m), m):
        z = word = 0
        blocks, zeros = [], [0]
        for t in range(2*m):
            z += 1 if t in I else -1
            if not t % 2 and z > 0:
                word |= 1 << (t//2)
            if not z:
                s = (t+1)//2
                blocks.append((1 << s)-(1 << zeros[-1]))
                zeros.append(s)
        assert not z
        yield word, tuple(blocks), tuple(zeros)


def d(s):
    return Q(comb(2*s, s), 4**s)


def bridge(m):
    rows = Counter(walks(m))
    occupation = Counter()
    last = [Counter() for j in range(m+1)]
    for (word, blocks, zeros), ct in rows.items():
        occupation[word.bit_count()] += ct
        for j in range(1, m+1):
            last[j][max(z for z in zeros if z < j)] += ct
    assert len(occupation) == m+1
    assert set(occupation.values()) == {comb(2*m, m)//(m+1)}
    for j in range(1, m+1):
        for v in range(j):
            a,b = j-v,m-j
            assert Q(last[j][v], 4**m) == d(v)*d(a-1)*d(b+1)*(b+1)/(a+b)
        for p in range(1, j):
            for q in range(p+1, m+1):
                assert sum(last[j][v] for v in range(p, q))*(m-q+1) <= (
                    last[j][p]*(2*(q-p)-1)*(m-p))
    return rows


def increasing(m):
    tables = [(0,), (1,)]
    for i in range(m):
        tables = [a+b for a in tables for b in tables
                  if all(u <= v for u, v in zip(a, b))]
    for f in tables:
        if f[-1] and not any(x and y for x,y in zip(f, reversed(f))):
            yield f


def full_gap(m, p, q):
    """Two unanimous wings and a specified tie breaker."""
    A,B = (1 << p)-1,(1 << m)-(1 << (q-1))
    return tuple(int(bool((w&A) and (w&B) and (w&A == A or w&B == B or w&1)))
                 for w in range(1 << m))


def criterion(m,p,q,L):
    if m-p+1 < 2*L or m-q+1 < L:
        return False
    return ((m-p+1)*(q-2*L) >= 2*q*L or
            (m-p+1)*(m-q+1) >= L*(4*p-2)*(2*(q-p)-1)*(m-p))


def scenarios(m, rows):
    top = (1 << m)-1
    profiles = []
    for i in range(m+1):
        for j in range(1,m+2):
            cut = (1 << i)-1 | (1 << m)-(1 << (j-1))
            masks = Counter()
            for (w, blocks, _), count in rows.items():
                active = sum(z for z in blocks if z & cut)
                masks[w,active] += count
            profiles.append(list(masks.items()))
    return profiles


def rule_checks(m, f, profiles):
    full = (1 << m)-1
    assert all(not val or (not f[full ^ w] and
               all(f[w | (1 << s)] for s in range(m))) for w,val in enumerate(f))
    p = max((w&-w).bit_length() for w in range(1 << m) if f[w])
    q = min(w.bit_length() for w in range(1 << m) if f[w])
    D = sum(not f[w] and not f[full^w] for w in range(1 << (m-1)))
    assert D == (1 << (m-1))-sum(f)
    g = q-p
    assert 0 <= g <= D.bit_length()
    assert all(f[w] or (w >> p).bit_count() < D.bit_length()
               for w in range((1 << p)-1, 1 << m, 1 << p))
    if not g or p+q > m+1:
        return 0,0
    L = D.bit_length()
    a,b = 1 << (p-1),1 << (q-1)
    delta, B = Q(L, m-p+1), Q(m-q+1,(4*p-2)*(2*g-1)*(m-p))
    valid = m-p+1 >= 2*L and m-q+1 >= L
    test = criterion(m,p,q,L)
    assert test == (valid and delta <= max(half-Q(L,q),B))
    for profile in profiles:
        gain,mass = [0]*4,[0]*4
        base = 0
        for (w,active),n in profile:
            typ = int(bool(a & active)) + 2*int(bool(b & active))
            mass[typ] += n
            base += n*f[w]
            gain[typ] += n*(f[w|active]-f[w])
        assert min(gain) >= 0
        if f[full^a]:
            assert gain[2] >= mass[2]*B
        if valid:
            assert 2*gain[3] >= mass[3]
            assert gain[1] >= mass[1]*(half-delta)
            assert gain[2] >= mass[2]*(half-Q(L,q))
        if test and f[full^a]:
            assert sum(mass)*sum(gain) >= base*(
                (1-2*delta)*mass[1]+2*delta*mass[2]+mass[3])
    return 1,int(test and f[full^a])


def numerical():
    for L in range(3,251):
        m = 8*L**3
        for q in range(5,2*L+2):
            for g in range(3,min(q-2,L)+1):
                assert criterion(m,q-g,q,L)
        assert 2*L*(2*L+1) <= (m+1)//2
    print("Uniform sufficient bound checked at the critical ranks, 3 <= ell <= 250.")


def main():
    num = checked = weights = 0
    for m in range(1,10):
        rows = bridge(m)
        tests = list(increasing(m)) if m <= 5 else [
            full_gap(m,p,q) for p in range(2,(m+1)//2+1)
            for q in range(p+1, min(m+1-p,p+4)+1)]
        profiles = scenarios(m,rows)
        for f in tests:
            left,right = rule_checks(m,f,profiles)
            num += 1
            checked += left
            weights += right
        print("m =",m,"walks =",sum(rows.values()),"rules =",len(tests))
    assert weights > 0
    print("Rules:",num,"conditional gain tests (rules):",checked,
          "weight tests (rules):",weights)
    numerical()
    print("PASS")


if __name__ == "__main__":
    main()
