"""Independent checks of the arithmetic behind check_sign_flows.py.

Run with python -I -B -S check_sign_review.py. Uses only the standard library.
The main script supplies the implementation under test. No large flows are run.
"""
from collections import defaultdict
from itertools import combinations
from math import comb, lcm
from pathlib import Path
from runpy import run_path
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O")
here = Path(__file__).resolve().parent
main = here / "check_sign_flows.py"
if not main.is_file():
    main = here.parent / "sixreview" / main.name
impl = run_path(str(main))


def cut_identity(m):
    """Test (6) on each word by directly listing walks, including crossed cuts."""
    n = 1 << m
    grid = range(m+1)
    def paths(k, l):
        for up in combinations(range(1, 2*m+1), m-k+l):
            h, z, zeros = 2*k, 0, [0] if k == 0 else []
            for t in range(1, 2*m+1):
                h += 1 if t in up else -1
                if h == 0:
                    zeros.append(t//2)
                if t % 2 and h > 0:
                    z |= 1 << (t//2)
            assert h == 2*l
            yield z, zeros

    # N*C_ih for the indicators of exact sign words, indexed by i, h, z.
    cuts = [[[0]*n for _ in grid] for _ in grid]
    for z, zeros in paths(0, 0):
        prefix = [(1 << min(t for t in zeros if t >= i))-1 for i in grid]
        suffix = [n-(1 << max(t for t in zeros if t <= m-j)) for j in grid]
        for i in grid:
            for j in grid:
                cuts[i][j][z | prefix[i] | suffix[j]] += 1

    # All z_i(k) have a common denominator den.
    den = lcm(*(comb(2*i, i) for i in grid))
    def delta(k):
        r = [den//comb(2*i, i)*comb(2*i, i-k) if i >= k else 0 for i in grid]
        a = [v-w for v, w in zip(r, [0]+r)]
        assert min(a) >= 0
        return a
    for k in grid:
        for l in grid:
            actual = [0]*n
            for z, _ in paths(k, l):
                actual[z] += den**2
            predicted = [0]*n
            for i, a in enumerate(delta(k)):
                for j, b in enumerate(delta(l)):
                    if a*b:
                        for z, t in enumerate(cuts[i][j]):
                            predicted[z] += a*b*t
            extra = (den**2*comb(2*m, m-k+l)
                     - den**2//comb(2*m, m)*comb(2*m, m-k)*comb(2*m, m-l))
            assert extra >= 0
            predicted[-1] += extra
            assert actual == predicted, (m, k, l)
    return n*(m+1)**2


def walks(m, k, l):
    # At time 2k, height 2h occurs comb(2k,h) times. All first k signs are 1.
    d = m-k-l
    state = {(0, h): comb(2*k, h) for h in range(2*k+1)}
    for j in range(d):
        new = defaultdict(int)
        for (z, h), count in state.items():
            for odd in (2*h-1, 2*h+1):
                word = z + ((odd > 0) << j)
                for y in ((odd-1)//2, (odd+1)//2):
                    if abs(y-l) <= m-k-j-1:  # can still reach height 2l
                        new[word, y] += count
        state = new
    ans = [0]*(1 << d)
    for (z, h), count in state.items():
        ans[z] += count*comb(2*l, h)  # last l signs are forced
    return ans


def rows(m):
    for k in range(m):
        for l in range(m-k):
            data = walks(m, k, l)
            assert data == impl["row"](m, k, l)
            assert sum(data) == comb(2*m, m-k+l)
            mask = (1 << k)-1 + (1 << m)-(1 << (m-l))
            words = [mask + (z << k) for z in range(len(data))]
            blocks = []
            for i in range(m):
                b = sum(v for w, v in zip(words, data) if (w >> i) & 1)
                assert b == impl["block"](m, k, l, i+1)
                blocks.append(b)
            yield k, l, words, data, blocks


def statuses(m):
    # A positive status can be read from the first and last missing positions.
    n = 1 << m
    first = [m+1]+[(w & -w).bit_length() for w in range(1, n)]
    last = [w.bit_length() for w in range(n)]
    for p in range(2, (m+1)//2+1):
        for q in range(p+1, m+2-p):
            st = [1 if first[~w] > q or last[~w] < p else
                  -1 if first[w] > p or last[w] < q else 0 for w in range(n)]
            assert st == impl["statuses"](m, p, q)
            yield p, q, st


def monotone(m):
    if m == 0:
        return [(0,), (1,)]
    half = monotone(m-1)
    return [a+b for a in half for b in half if all(x <= y for x, y in zip(a, b))]


def small(m, table):
    mu = table[0][3]
    M = sum(mu)//2
    count = 0
    for f in monotone(m):
        if any(a and b for a, b in zip(f, f[::-1])):
            continue
        count += 1
        base = sum(x*y for x, y in zip(mu, f))
        ok = set(range(m))
        for k, l, words, data, blocks in table:
            hits = sum(f[w]*v for w, v in zip(words, data))
            ok = {i for i in ok if M*hits >= base*blocks[i]}
        assert ok
    return count


def projections(m, table, p, q, st):
    mu = table[0][3]
    model = impl["Projections"](m, p, q)
    tests = 0
    for k, l, words, data, _ in table[1:]:
        d = m-k-l
        bit = 1 if k else 1 << (m-1)
        B, C = [0]*len(data), [0]*len(data)
        pi = [(w >> k) % len(data) for w in range(len(mu))]
        for w, z in enumerate(pi):
            if st[w] >= 0:
                B[z] += mu[w]
                if st[~w] >= 0:
                    C[z] += mu[w]
        status = [st[w] for w in words]
        assert model.get(k, l) == (status, B, C)
        if m > 5:
            continue
        for x in monotone(d):
            if any(s and (s > 0) != b for s, b in zip(status, x)):
                continue
            E = [st[w] >= 0 and x[z] for w, z in enumerate(pi)]
            f = [int(e and (not E[~w] or bool(w & bit))) for w, e in enumerate(E)]
            assert all(not b or not f[~w] for w, b in enumerate(f))
            assert all(f[w] == x[z] for z, w in enumerate(words))
            assert all(not s or (s > 0) == b for s, b in zip(st, f))
            assert all(not b or all(f[w | (1 << i)] for i in range(m))
                       for w, b in enumerate(f))
            U = sum(b*t for b, t in zip(B, x))
            U -= sum(C[z]*x[z]*x[~z] for z in range(len(x)//2))
            assert sum(v*t for v, t in zip(mu, f)) == U
            tests += 1
    return tests


def cuts():
    # Inspect the tiny trial graphs in a private copy of the driver.
    check = impl["lower_bound"]
    env = check.__globals__
    original = env["prove_flow"]
    env["stats"] = {"direct": 0, "flows": 0}
    rng = Random(20261230)
    tested = 0

    def inspect(arcs, source, sink, target):
        nonlocal tested
        for x, value in legal:
            side = {source} | {i if bit else 8+i for i, bit in enumerate(x)}
            cost = sum(c for a, b, c in arcs() if a in side and b not in side)
            assert cost == target+2*value
            tested += 1
        return original(arcs, source, sink, target)

    env["prove_flow"] = inspect
    try:
        for mode in range(4):
            st = [-1]+[0]*(6-mode)+[1]*(1+mode)
            for _ in range(40):
                c = [rng.randrange(-15, 16) for _ in st]
                u = [rng.randrange(12) for _ in range(4)]
                weight = u+u[::-1] if mode else None
                legal = []
                for x in monotone(3):
                    if any(s and (s > 0) != b for s, b in zip(st, x)):
                        continue
                    both = [i for i in range(4) if x[i] and x[~i]]
                    if not mode and both:
                        continue
                    value = sum(a*b for a, b in zip(c, x))+sum(u[i] for i in both)
                    legal.append((x, value))
                if check(st, c[:], weight):
                    assert min(val for x, val in legal) >= 0
    finally:
        env["prove_flow"] = original
    assert tested and env["stats"]["direct"] and env["stats"]["flows"]
    return tested


def audit():
    nr = np = ns = nx = nc = 0
    for m in range(1, 17):
        if m <= 6:
            nc += cut_identity(m)
        impl["runs"].cache_clear()
        impl["row"].cache_clear()
        if m <= 7:
            table = list(rows(m))
            nr += len(table)
            if m <= 5:
                ns += small(m, table)
        else:
            nr += sum(1 for _ in rows(m))
        for p, q, st in statuses(m):
            np += 1
            if m <= 7:
                nx += projections(m, table, p, q, st)
    assert (nr, np, ns, nx, nc) == (816, 252, 2745, 381, 4860)
    print(f"PASS rows={nr} pivot pairs={np} complete rules={ns} completions={nx} "
          f"network cuts={cuts()} cut transfer identities={nc}")


if __name__ == "__main__":
    audit()
