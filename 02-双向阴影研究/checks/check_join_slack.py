"""Independent integer test of (5) in join-lifts.tex.

Run with python -I -B -S check_join_slack.py . No project imports.
Each row also checks the refinement from the deterministic-cut proof
in join-theorem.tex. For m <= 6 all admissible sign deletions are tested.
At larger ranks we take the whole product and the smallest allowed rule.
"""
from collections import defaultdict
from functools import lru_cache
from math import comb

if not __debug__:
    raise SystemExit("Enable assertions.")


def signs(m):
    """Transfer by unit steps. A low bit records an early time."""
    rows = []
    for k in range(m+1):
        d = {(2*k, 0): 1}
        for j in range(2*m):
            e = defaultdict(int)
            for (z, w), count in d.items():
                for h in z-1, z+1:
                    if 2*m-j-1+h < 0:
                        continue
                    flag = 1 << (j//2) if j % 2 == 0 and h > 0 else 0
                    e[h, w | flag] += count
            d = e
        for l in range(m+1):
            a = tuple(d[2*l, w] for w in range(1 << m))
            assert sum(a) == comb(2*m, m-k+l)
            rows.append(a)
    return rows


def pack(v):
    # The signed coefficients may be negative. We offset only the final sum.
    return sum(c << (80*i) for i, c in enumerate(v))


def costs(m, s, rows):
    """For a tested f with product g, form
        sum_{w in f} cost[w] - charge * |G_g| - constant.

    Put N=C(2m,m), D=D_m(k-l), T=D_m(k)D_m(l), b=ND-T,
    F=|G_f|, A=|G_g| and let G,H be the lifted counts of f,H_s.
    Then the digits before the guard offset are the following expressions.

    Lift proof (5), times 2N^2*T, u=T*(1-alpha*beta)
        2N^2*T*G - 4N*T*F*H - (N-2F)*b*(T+u) - 2u*T*(A-F).
    Deterministic proof, times N^2, v=T*(1-M)
        N^2*G - 2N*F*H - (N-2F)*b - v*(A-F).
    Here M is the actual two-cut nonactivation probability.
    """
    N = comb(2*m, m)
    # Both cleared quantities have absolute value at most 12*N^5.
    assert 12*N**5 < 1 << 79
    neg = [sum(c for w, c in enumerate(r) if not (w >> (s-1) & 1))
           for r in rows]
    cw = [[] for _ in rows[0]]
    charge, constant = [], []
    for j, row in enumerate(rows):
        k, l = divmod(j, m+1)
        D = comb(2*m, m-k+l)
        H = D-neg[j]
        T = comb(2*m, m-k)*comb(2*m, m-l)
        b = N*D-T
        u = T-4*neg[(m+1)*k]*neg[l]
        v = T-2*N*neg[j]
        assert 0 <= v <= u <= T and b >= 0
        charge.extend((2*u*T, v))
        constant.extend((N*b*(T+u), N*b))
        for w, (a, h) in enumerate(zip(rows[0], row)):
            cw[w].extend((2*N*N*T*h + (2*b*(T+u)+2*u*T-4*N*T*H)*a,
                          N*N*h + (2*b+v-2*N*H)*a))
    guard = pack([1 << 79]*len(constant))
    return tuple(pack(t) for t in cw), pack(charge), guard-pack(constant), guard


@lru_cache(None)
def upsets(m):
    if not m:
        return (0, 1)
    h = 1 << (m-1)
    return tuple((b << h) | a for b in upsets(m-1)
                 for a in upsets(m-1) if not a & ~b)


def reflect(f, m):
    # The complement of a word w has index 2^m-1-w.
    return int(format(f, f"0{1 << m}b")[::-1], 2)


@lru_cache(None)
def intersecting(m):
    return tuple(a for a in upsets(m) if a and not (a & reflect(a, m)))


def members(f):
    while f:
        b = f & -f
        yield b.bit_length()-1
        f -= b


def all_rules(m):
    # Split by the last sign. The lower part is contained in the
    # upper part and disjoint from the reflected upper part.
    h = 1 << (m-1)
    for b in upsets(m-1):
        if not b:
            continue
        allowed = b & ~reflect(b, m-1)
        for a in upsets(m-1):
            if not a & ~allowed:
                yield (b << h) | a


def every_deletion(m, rows):
    n = 0
    co = [costs(m, s, rows) for s in range(1, m+1)]
    proj = [set(intersecting(s)) for s in range(1, m)]
    for f in all_rules(m):
        for s, (cost, charge, start, mask) in enumerate(co, 1):
            a = f >> ((1 << m)-(1 << s))
            if s != m and a not in proj[s-1]:
                continue
            r = m-s+1
            if s == 1:
                b = f
            else:
                b = sum(((f >> (((i+1) << (s-1))-1)) & 1) << i
                        for i in range(1 << r))
                if b not in proj[r-1]:
                    continue
            A = sum(h for w, h in enumerate(rows[0])
                    if (a >> (w % (1 << s)) & 1) and (b >> (w >> (s-1)) & 1))
            test = start + sum(cost[w] for w in members(f)) - charge*A
            assert test & mask == mask
            n += 1
    return n


def extremal_deletions(m, rows):
    n = 0
    for s in range(1, m+1):
        r = m-s+1
        if min(r, s) > 4 or max(r, s) > 5:
            continue
        cost, charge, start, mask = costs(m, s, rows)
        for b in intersecting(r):
            whole, thin = [0]*(1 << s), [0]*(1 << s)
            for v in members(b):
                for low in range(1 << (s-1)):
                    w = (v << (s-1)) | low
                    u = w % (1 << s)
                    whole[u] += cost[w]-charge*rows[0][w]
                    thin[u] -= charge*rows[0][w]
                    if u+1 == 1 << s or v+1 == 1 << r:
                        thin[u] += cost[w]
            for a in intersecting(s):
                indices = tuple(members(a))
                for t in (whole, thin):
                    test = start + sum(t[w] for w in indices)
                    assert test & mask == mask
                n += 2
    return n


if __name__ == "__main__":
    total = 0
    for m in range(1, 9):
        rows = signs(m)
        n = (every_deletion if m <= 6 else extremal_deletions)(m, rows)
        cnt = (m+1)**2*n
        total += cnt
        print("m", m, "labelled tests", n, "lifts", cnt)
    print("ordered lifts per bound", total)
    print("PASS")
