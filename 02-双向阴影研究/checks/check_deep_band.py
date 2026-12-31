"""Integer checks for One mixture for a range of depths.

Python 3.10+, standard library. Keep assertions enabled.
The polynomial identities are verified by finite differences.
Path counts and Boolean truth tables provide independent finite tests.
The proof for arbitrary rank is in deep-band.tex.
"""
from collections import Counter
from functools import lru_cache
from math import comb

if not __debug__:
    raise SystemExit('Remove -O.')

@lru_cache(None)
def B(n, j=0):
    return comb(2*n, n-j) if 0 <= n-j <= 2*n else 0

@lru_cache(None)
def A(n, j):
    return B(n, j)-B(n, j+1)

def theorem(m, k, l):
    return ((k == l == 0) or 2*max(k, l) >= m or
            min(2*k+1, m-l)*min(2*l+1, m-k)*B(m, k+l) <= B(m, k-l))

def bits(m):
    return (1 << m)-1

def paths(m, k, l):
    """Count up-step sets from 2k to 2l, recording odd signs from bit 0."""
    cur = {(2*k, 0): 1}
    for j in range(2*m):
        nxt = Counter()
        for (h, x), num in cur.items():
            for z in (h-1, h+1):
                if abs(2*l-z) > 2*m-j-1:
                    continue
                y = x | ((1 << (j//2)) if j % 2 == 0 and z > 0 else 0)
                nxt[z, y] += num
        cur = nxt
    table = Counter({x: num for (h, x), num in cur.items() if h == 2*l})
    assert sum(table.values()) == B(m, k-l)
    return table

def check_paths(end=8):
    pairs = events = words = 0
    for m in range(1, end+1):
        top = bits(m)
        base = paths(m, 0, 0)
        assert len(base) == 1 << m
        for x in range(top+1):
            assert base[x] == base[top ^ x]
        for k in range(m+1):
            axis = paths(m, k, 0)
            for l in range(m+1):
                lifted = paths(m, k, l)
                pairs += 1
                for x in range(top):
                    neg = top ^ x
                    a = (neg & -neg).bit_length()-1
                    c = m-neg.bit_length()
                    assert lifted[x]*A(a,0)*A(c,0) == base[x]*A(a,k)*A(c,l)
                    if min(2*k+1,m-l)*min(2*l+1,m-k)*B(m,k+l) <= B(m,k-l):
                        assert lifted[x]*B(m) <= base[x]*B(m,k-l)
                    words += 1
                if 2*k < m:
                    continue
                for s in range(m):
                    p = sum(n for x,n in lifted.items() if (x >> s) & 1)
                    assert 2*m*p >= (m+k)*B(m,k-l)
                for t in range(1, m-k+1):
                    for z in range(0, 1 << t, 2):
                        U = range(z << (m-t), (z+1) << (m-t))
                        Q = sum(lifted[x] for x in U)
                        Q0 = sum(axis[x] for x in U)
                        P = sum(base[x] for x in U if x & bits(t) == bits(t))
                        assert Q*B(m,k) <= Q0*B(m,k-l)
                        assert 2*Q0*B(m) <= 3*P*B(m,k)
                        events += 1
    print('paths: m <=', end, 'pairs', pairs, 'words', words, 'suffixes', events)

def differences():
    def D(t, x):
        m = 2*t+2+x
        u = x+3
        den = (2*m-2*t+1)*(m-t+1)*(u-1)*(u-2)*(2*t+1)
        num4 = (m-2*t)*(3*m-2*t+2)*(t+1)*(2*u-1)*(2*u-3)
        return 4*den-num4
    def fd(f, d):
        return sum((-1)**(d-j)*comb(d,j)*f(j) for j in range(d+1))
    # Degree at most 3 in t, at most 4 in x.
    assert [fd(lambda x: D(1,x),j) for j in range(5)] == [-48,138,204,72,0]
    table = [[fd(lambda y: fd(lambda x: D(2+y,x),j),i)
              for j in range(5)] for i in range(4)]
    assert table == [[360,1575,1698,696,96],[936,2757,2454,816,96],
                     [720,1704,1152,192,0],[192,384,192,0,0]]
    print('section 11: polynomial identities verified by forward differences')

def check_ratios(end=96):
    cases = 0
    for m in range(2, end+1):
        for t in range(1, m//2+1):
            u = m-2*t+1
            L = sum(h*B(t,h)*B(u,h)//t for h in range(1,t+1))
            assert 2*(t+u)*L == u*B(t)*B(u)
            for k in range((m+1)//2, m-t+1):
                num = comb(2*m-2*t+1,m-t-k)*B(m)
                den = L*B(m,k)
                assert 2*num <= 3*den
                if t+1 <= m-k:
                    nn = comb(2*m-2*t-1,m-t-k-1)*B(m)
                    dd = B(m,k)*(u-2)*B(t+1)*B(u-2)//(2*(m-t))
                    rn = (m-t-k)*(m-t+k+1)*(t+1)*(2*u-1)*(2*u-3)
                    rd = (2*m-2*t+1)*(m-t+1)*(u-1)*(u-2)*(2*t+1)
                    assert nn*den*rd == num*dd*rn
                    assert rn <= rd or (m,t,k) == (4,1,2)
                cases += 1
    print('boundary ratios: m <=', end, 'triples', cases)

def check_merge(limit=40):
    count = 0
    for a in range(limit):
        for c in range(limit-a):
            m = a+c+1
            for k in range(a+1):
                for l in range(c+1):
                    assert B(a,k)*B(c,l)*B(m) <= B(m,k+l)*B(a)*B(c)
                    count += 1
    print('merging: m=a+c+1 <=', limit, 'cases', count)

def check_rules(limit=5):
    # Each monotone truth table on m inputs has two monotone restrictions
    # on the last bit. The lower truth table is contained in the upper.
    tables = [0,1]
    total = 0
    count = 0
    for m in range(1,limit+1):
        n = 1 << (m-1)
        tables = [a | (b << n) for a in tables for b in tables if not a & ~b]
        assert len(tables) == (2,3,6,20,168,7581)[m]
        top = bits(m)
        base = paths(m,0,0)
        lifted = {(k,l): paths(m,k,l) for k in range(m+1) for l in range(m+1)
                  if theorem(m,k,l)}
        for truth in tables:
            G = {x for x in range(1 << m) if truth >> x & 1}
            if not G or any(top ^ x in G for x in G):
                continue
            total += 1
            mass = sum(base[x] for x in G)
            for direction in [1,-1]:
                star = set(G)
                for D in sorted(range(1,top+1),key=lambda d:
                                (min(d.bit_length(),m+1-(d & -d).bit_length()),direction*d)):
                    if top ^ D not in G and all(D & x for x in star):
                        star.add(D)
                assert len(star) == n and all(top ^ x not in star for x in star)
                s = min(i for i in range(1,m+1) if bits(i) in star)
                assert top ^ bits(s-1) in star
                for (k,l), nu in lifted.items():
                    p = sum(num for x,num in nu.items() if x >> (s-1) & 1)
                    a = sum(nu[x] for x in G)
                    b = sum(nu[x] for x in star)
                    assert b >= p
                    assert (b-a)*B(m) <= (B(m)-2*mass)*p
                    assert a*B(m) >= 2*mass*p
                    count += 1
    print('truth tables: m <=',limit,'nonempty intersecting rules',total,
          'comparisons in two tie orders',count)

if __name__ == '__main__':
    differences()
    check_merge()
    check_ratios()
    check_paths()
    check_rules()
    m = 1000
    missed = sum(not theorem(m,k,l) for k in range(m//2) for l in range(m//2))
    assert missed == 13337 and (m+1)**2-missed == 988664
    print('m=1000: covered', (m+1)**2-missed, 'uncovered', missed)
    print('PASS: all integer checks for the simultaneous range of depths.')
