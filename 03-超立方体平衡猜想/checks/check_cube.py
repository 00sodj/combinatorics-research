"""Exact independent-set tables for Q1,...,Q6. Uses only the standard library.

Entry [i][j] counts independent sets with i even and j odd vertices.
Q6 is split across the final coordinate. An orbit compression on the first
face replaces the 2^32 pairs of one-parity subsets by a few million pairs.
The other face runs over all its subsets for every representative.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import permutations
from math import comb
import json, sys

ROOT = Path(__file__).resolve().parent
DATA = ROOT / 'cube-counts.json'


def sides(d):
    vertices = range(1 << d)
    return tuple([v for v in vertices if v.bit_count() % 2 == parity] for parity in (0, 1))


def neighborhoods(left, right, d):
    where = {v: i for i, v in enumerate(right)}
    adj = [sum(1 << where[x ^ (1 << k)] for k in range(d)) for x in left]
    table = [0] * (1 << len(left))
    for a in range(1, len(table)):
        bit = a & -a
        table[a] = table[a ^ bit] | adj[bit.bit_length() - 1]
    return table


def face_orbits(d, left):
    # Every coordinate permutation followed by an even translation acts
    # on both faces and preserves the matching between them.
    where = {x: i for i, x in enumerate(left)}
    maps = []
    for perm in permutations(range(d)):
        order = [sum(((x >> i) & 1) << perm[i] for i in range(d)) for x in left]
        for shift in left:
            maps.append(tuple(1 << where[y ^ shift] for y in order))
    seen = set()
    for a in range(1 << len(left)):
        if a in seen:
            continue
        positions = [i for i in range(len(left)) if (a >> i) & 1]
        orbit = {sum(mp[i] for i in positions) for mp in maps}
        assert a in orbit and seen.isdisjoint(orbit)
        seen.update(orbit)
        yield a, len(orbit)
    assert len(seen) == 1 << len(left)


def profile(d):
    m = 1 << (d - 1)
    # prof[i][a] = number of choices of i even sites leaving a free odd sites.
    prof = [[0] * (m + 1) for _ in range(m + 1)]
    if d <= 5:
        even, odd = sides(d)
        for x, nb in enumerate(neighborhoods(even, odd, d)):
            prof[x.bit_count()][m - nb.bit_count()] += 1
    else:
        assert d == 6
        even, odd = sides(d-1)
        fn = neighborhoods(even, odd, d-1)
        sn = neighborhoods(odd, even, d-1)
        reps = list(face_orbits(d-1, even))
        print(f'Q6 first face: {len(reps)} orbits, {len(reps)*len(sn)} representative pairs.')
        for a, multiplicity in reps:
            i0 = a.bit_count()
            u = fn[a]
            for b, v in enumerate(sn):
                # Even globally means locally even in face one, odd in face two.
                free = m - (u | b).bit_count() - (a | v).bit_count()
                prof[i0+b.bit_count()][free] += multiplicity
    for i, row in enumerate(prof):
        assert sum(row) == comb(m, i)
        assert not any(row[m-i+1:])  # a fixed perfect matching
    out = [[sum(count*comb(free, j) for free, count in enumerate(row) if free >= j)
            for j in range(m+1)] for row in prof]
    assert out == [list(z) for z in zip(*out)]
    assert all(out[0][j] == comb(m, j) for j in range(m+1))
    assert all(out[1][j] == m * comb(m-d, j) for j in range(m+1))
    # Independent formula for two even vertices, with either zero or two common neighbours.
    if d >= 2:
        close = m * comb(d, 2) // 2
        far = comb(m, 2) - close
        for j in range(m + 1):
            assert out[2][j] == close*comb(m-2*d+2, j) + (far*comb(m-2*d, j) if far else 0)
    return out


def direct(d):
    # Independent comparison through d=4, checking adjacency, not using profiles.
    m = 1 << (d-1)
    even, odd = sides(d)
    E = sum(1 << x for x in even)
    O = sum(1 << x for x in odd)
    edge = [(1 << x) | (1 << y) for x in even for y in odd if (x ^ y).bit_count() == 1]
    tab = [[0] * (m+1) for _ in range(m+1)]
    for mask in range(1 << (2*m)):
        if all(mask & a != a for a in edge):
            tab[(mask & E).bit_count()][(mask & O).bit_count()] += 1
    return tab


def balanced(tab, activity, theta):
    p = activity / (1 + activity)
    limit = theta * p * (2 * (len(tab) - 1))
    total = good = 0
    for i, row in enumerate(tab):
        for j, count in enumerate(row):
            wt = count * activity ** (i+j)
            total += wt
            if min(i, j) > limit:
                good += wt
    return good / total


def main():
    if not __debug__:
        raise SystemExit('Do not use -O')
    tables = {}
    for d in range(1, 7):
        tab = profile(d)
        if d <= 4:
            assert tab == direct(d)
        tables[str(d)] = tab
        val = balanced(tab, F(1), F(1, 10))
        if d == 3:
            assert val == F(4, 35)
            assert balanced(tab, F(1), F(1, 4)) == 0
        if d == 4:
            assert balanced(tab, F(1), F(1, 8)) < val
        print(f'Q{d}: {sum(map(sum,tab))} sets, P(balance at lambda=1, theta=1/10) = {val}')
    if sys.argv[1:] == ['--create']:
        with DATA.open('x', encoding='utf8', newline='\n') as out:
            json.dump(tables, out, separators=(',', ':'))
            out.write('\n')
    elif sys.argv[1:]:
        raise SystemExit('No arguments expected')
    assert tables == json.loads(DATA.read_text(encoding='utf8'))
    print('PASS: exact parity counts, strict threshold and independent enumeration checks.')


if __name__ == '__main__':
    main()
