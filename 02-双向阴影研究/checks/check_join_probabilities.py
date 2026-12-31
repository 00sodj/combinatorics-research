"""Certify the join comparison by integer counts of return times.

No sign or path rules are enumerated. Standard library, one thread.
Run with python -I -B -S check_join_probabilities.py
"""
from math import comb

if not __debug__:
    raise SystemExit("Enable assertions.")


def tables(n):
    central = [comb(2*i, i) for i in range(n+1)]
    catalan = [v//(i+1) for i, v in enumerate(central)]
    # Index z=0,...,s-1 represents positive height 2*z+1.
    endpoints = [[comb(2*s-1, s-z-1) for z in range(s)]
                 for s in range(n+1)]
    first = [[(2*z+1)*v//(2*s-1) for z, v in enumerate(row)]
             for s, row in enumerate(endpoints)]
    for s in range(1, n+1):
        for z in range(s):
            assert sum(central[s-j]*first[j][z] for j in range(z+1, s+1)) == endpoints[s][z]
    return central, catalan, endpoints, first


def check_rank(m, data):
    central, catalan, endpoints, first = data
    N = central[m]//2
    rows = weak_bad = 0
    strong_bad = []
    for s in range(2, (m+1)//2+1):
        r = m+1-s
        # W[u] counts positive orientations with height <=2*u-1.
        W = [0]
        for z in range(s):
            W.append(W[-1]+endpoints[s][z]*endpoints[r][z])
        W.extend([N]*(r-s))
        assert W[s] == N
        # T[u][v] counts nonactivation on both sides.
        # R[u][v] counts right nonactivation with height <=2*u-1.
        # L[u][v] counts left nonactivation with height <=2*v-1.
        T, L, R = ([[0]*(r+1)] for _ in range(3))
        for u in range(1, s+1):
            ts = ls = rs = 0
            t, l, k = [0], [0], [0]
            for v in range(1, r+1):
                ts += central[s-u]*central[r-v]*catalan[u+v-2]
                if v <= u:
                    ls += central[s-u]*first[u][v-1]*endpoints[r][v-1]
                if u <= v:
                    rs += central[r-v]*first[v][u-1]*endpoints[s][u-1]
                t.append(ts+T[-1][v])
                l.append(ls+L[-1][v])
                k.append(rs+R[-1][v])
            T.append(t)
            L.append(l)
            R.append(k)
        assert T[s][r] == R[s][r] == L[s][r] == N
        assert all(T[u][r] == L[u][r] for u in range(1, s+1))
        assert all(T[s][v] == R[s][v] for v in range(1, r+1))
        for u in range(1, s):
            for v in range(1, r):
                M = T[u][v]
                x, y = T[u][r], T[s][v]
                if (N+M)*x*y < N*M*(x+y):
                    weak_bad += 1
                left, right = L[u][v], R[u][v]
                assert 0 < M <= min(left, right)
                assert left*N >= x*W[v] and right*N >= y*W[u]
                # Strong condition with support truncation, after clearing denominators.
                slack = (N+M)*left*right - M*(left*W[u]+right*W[v])
                if slack < 0:
                    strong_bad.append((m, s, s-u, r-v))
                rows += 1
    return rows, weak_bad, strong_bad


if __name__ == "__main__":
    data = tables(87)
    total = before = 0
    first_weak = None
    for m in range(1, 87):
        rows, weak, bad = check_rank(m, data)
        assert not bad, bad[0]
        total += rows
        if weak and first_weak is None:
            first_weak = m
        if first_weak is None:
            before += rows
    print("Plain condition through", first_weak-1, "rows", before)
    print("Truncated condition through 86, rows", total)
    assert (first_weak, before, total) == (52, 138125, 1125740)
    _, _, bad = check_rank(87, data)
    assert len(bad) == 4
    print("At 87 only the sufficient test fails on", len(bad), "rows")
    print("One such (m, s, i, h)", bad[0])
    print("PASS")
