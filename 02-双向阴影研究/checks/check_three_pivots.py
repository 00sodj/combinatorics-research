"""Check the affine inequalities for Three marks for a pivot gap of two.

Standard-library only. Run python -I -B -S check_three_pivots.py
with assertions enabled. The four return classes are counted by enumerating
actual up-step sets. All arithmetic is on integers.
"""
from functools import lru_cache
from itertools import combinations
from math import comb, lcm

if not __debug__:
    raise RuntimeError("Enable assertions")


def bridges(m):
    for up in combinations(range(1, 2*m+1), m):
        z, height, zero = 0, 0, [0]
        for time in range(1, 2*m+1):
            height += 1 if time in up else -1
            if not height:
                zero.append(time//2)
            if time % 2 and height > 0:
                z |= 1 << (time//2)
        yield z, zero


def count(m, p):
    # Layer names 0,1,2,3 denote O,L,R,B, respectively.
    n = 1 << m
    r = m-1-p
    grid = [(i, h) for i in range(m+1) for h in range(m+1)]
    orig = [[0]*n for _ in range(4)]
    raised = [{k: [0]*n for k in grid} for _ in range(4)]
    active = [{k: [0]*4 for k in grid} for _ in range(4)]
    eta, beta, ds, gs = ([0]*n for _ in range(4))
    for z, zz in bridges(m):
        layer = (p in zz)+2*((p+1) in zz)
        orig[layer][z] += 1
        u, v, w = [(z >> pos) & 1 for pos in (p-1, p, p+1)]

        if layer == 3:
            if not u:                 # left negative last sign
                eta[z | (n-(1 << p))] += 1
            if not w:                 # right negative last sign
                beta[z | ((1 << (p+1))-1)] += 1
        if layer == 1 and u and not v:
            assert not w
            ds[z] += 1
        if layer == 2 and not v and w:
            assert not u
            gs[z] += 1
        left = [(1 << min(j for j in zz if j >= i))-1 for i in range(m+1)]
        right = [n-(1 << max(j for j in zz if j <= m-h)) for h in range(m+1)]
        for i, h in grid:
            mask = left[i] | right[h]
            raised[layer][i, h][z | mask] += 1
            pattern = (mask >> (p-1)) & 7
            for s in range(3):
                active[layer][i, h][s] += (pattern >> s) & 1
            active[layer][i, h][3] += bool(pattern & 5)

    sizes = [sum(x) for x in orig]
    o, l, r0, b = sizes
    assert sum(sizes) == comb(2*m, m)
    assert b == 2*comb(2*p, p)*comb(2*r, r)
    assert l*(r+1) == b*r and r0*(p+1) == b*p
    assert 3*o >= sum(sizes) >= 2*(b+max(l, r0))
    assert sum(eta)*2 == b == 2*sum(beta)
    assert sum(ds)*4 == l and sum(gs)*4 == r0

    # W*alpha = W/2 + A dot f, W*gamma = W/2 + G dot f.
    W = 2*lcm(b, l, r0)
    A = [2*W//l*d - W//b*e for d, e in zip(ds, eta)]
    G = [2*W//r0*g - W//b*v for g, v in zip(gs, beta)]
    forms = [("alpha", W//2, A), ("gamma", W//2, G),
             ("centre", 0, [-x-y for x, y in zip(A, G)])]
    for i, h in grid:
        out = i <= p and h <= r
        auto = i >= p+2 or h >= r+2 or (i >= p+1 and h >= r+1)
        if out:
            # Conditional on B, these events are independent. Conditional
            # on O, the probability of activity is at least their union on B.
            a, v, j, union = active[3][i, h]
            assert v == 0
            assert b*union == (a+j)*b-a*j
            assert min(active[0][i,h][:3])*b >= o*union
        elif not auto:
            assert 2*min(sum(active[c][i,h][s] for c in range(4))
                         for s in range(3)) >= sum(sizes)
        for layer in range(4):
            a, v, j, union = active[layer][i, h]
            u, z = orig[layer], raised[layer][i, h]
            # W times the layer size times (twice gain minus activity cost).
            const = -W//2*(a+j)
            row = [2*W*(y-x) - (a-v)*left - (j-v)*right
                   for x, y, left, right in zip(u, z, A, G)]
            if layer == 3 and out:
                # Add the allowed loss, union * delta_B / 3.
                const = 3*b*const + union*b*W
                row = [3*b*y - 2*W*union*x for x, y in zip(u, row)]
            if layer == 3 and not out and not auto:
                # Add (b*delta_B + size_other*delta_other) / 2.
                other = 2 if i == p+1 else 1
                const += W//2*(b+sizes[other])
                row = [q-W*(x+y) for x, y, q in zip(u, orig[other], row)]
            forms.append(((layer, i, h), const, row))
    return forms


def test(m, p, batch=24):
    n = 1 << m
    allforms = count(m, p)
    up = [sum(1 << y for y in range(n) if x & y == x) for x in range(n)]
    down = [sum(1 << y for y in range(n) if x & y == y) for x in range(n)]
    fixed = excluded = 0
    for z in ((1 << (p+2))-1, n-(1 << (p-1)), n-1-(1 << p)):
        fixed |= up[z]
        excluded |= down[n-1-z]
    assert not fixed & excluded
    initial = ((1 << n)-1) ^ (fixed | excluded)
    assert not initial & 1

    # Each row is minimized separately. Batching caps memory demand.
    for start in range(0, len(allforms), batch):
        data = allforms[start:start+batch]
        weights = list(zip(*(row for name, c, row in data)))
        @lru_cache(None)
        def solve(mask):
            if not mask:
                return 1, (0,)*len(data)
            # A maximal word has no free proper superset.
            x = mask.bit_length()-1
            no, lhs = solve(mask & ~down[x])
            yes, rhs = solve(mask & ~(up[x] | down[n-1-x]))
            return no+yes, tuple(min(a,b+c) for a,b,c in zip(lhs, rhs, weights[x]))

        rules, score = solve(initial)
        states = solve.cache_info().currsize
        solve.cache_clear()
        for (name, c, row), v in zip(data, score):
            minimum = c+v+sum(a for z, a in enumerate(row) if (fixed >> z) & 1)
            assert minimum >= 0, (m, p, name, minimum)
    print(f"m={m} p={p} rules={rules} states={states} inequalities={len(allforms)}",
          flush=True)
    return rules, states, rules*len(allforms)


def ratios(limit=100):
    # Check the word-likelihood formula by explicit ballot counts, then
    # the four part probabilities and elementary constants for every split.
    for p in range(2, limit+1):
        for n in range(1, p+1):
            cat = comb(2*n, n)//(n+1)
            starred = comb(2*n, n-1)-(comb(2*n, n-2) if n >= 2 else 0)
            assert 3*n*cat == (n+2)*starred
            assert (n+2)*p >= (p+2)*n
        for r in range(2, limit+1):
            m = p+r+1
            total = comb(2*m, m)
            b = 2*comb(2*p, p)*comb(2*r, r)
            l, right = b*r//(r+1), b*p//(p+1)
            assert 3*(total-b-l-right) >= total >= 2*(b+max(l, right))
    print(f"PASS ratios and return masses, 2 <= p,r <= {limit}")


def main():
    ratios()
    data = [test(m, p) for m in range(5, 7) for p in range(2, m-2)]
    nr, ns, nt = map(sum, zip(*data))
    print(f"PASS {nr} combinations, {ns} distinct subproblems, {nt} inequalities.")


if __name__ == "__main__":
    main()
