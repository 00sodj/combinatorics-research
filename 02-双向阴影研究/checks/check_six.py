"""Exact finite checks for the six-mark reduction. Python 3.10+, standard library.

Sign sets are bit masks. Bit 0 denotes label 1. Arrays omit the empty set.
All identities use integers, with a separate positive denominator.
"""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Run without -O so that all checks are active.")

U = range(1, 16)
MASTERS = [tuple(map(int, s)) for s in
           ("002020400242224", "001022402243334", "003022302230444")]


def monotone(n):
    """Each Boolean upset is a lower slice contained in its upper slice."""
    if n == 0:
        return [0, 1]
    prev = monotone(n - 1)
    size = 1 << (n - 1)
    return [x | (y << size) for x in prev for y in prev if not (x & ~y)]


def images(p):
    return [sum(1 << b for a, b in enumerate(p) if x >> a & 1)
            for x in range(1 << len(p))]


def perm_images(g):
    for p in permutations(range(4)):
        ix = images(p)
        yield tuple(g[ix[x] - 1] for x in U)


def base_rows():
    rows = [tuple(2 * (b >> x & 1) for x in U)
            for b in monotone(4) if b and not any(
                b >> x & 1 and b >> (15 ^ x) & 1 for x in range(16))]
    assert len(rows) == 80
    for p in permutations(range(4)):
        h = [0] * 15
        ix = images(p)
        for x in (3, 6, 12, 7, 14):
            h[ix[x] - 1] = 1
        for x in (11, 13, 15):
            h[ix[x] - 1] = 2
        if tuple(h) not in rows:
            rows.append(tuple(h))
    assert len(rows) == 92
    return rows


def unit(a):
    assert 1 <= abs(a) <= 15
    return tuple((1 if a > 0 else -1) * int(abs(a) == x) for x in U)


def mul(a, b):
    return tuple(a[x] * b[y] + (a[y] * b[x] if x < y else 0)
                 for x in range(15) for y in range(x, 15))


def minus(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def product_rows(s):
    for a in U:
        if s[a - 1] > 0:
            continue
        for b in U:
            c = a & b
            if not c or c == a or c == b:
                continue
            if s[b - 1] > 0:
                # Mixed signs. The intersection is negative, the union positive.
                assert s[c - 1] < 0 and s[(a | b) - 1] > 0
                yield minus(mul(unit(-c), unit(a | b)), mul(unit(-a), unit(b)))
            elif a < b:
                # Two negatives. Both set differences are negative.
                assert s[(a ^ c) - 1] < 0 and s[(b ^ c) - 1] < 0
                yield minus(mul(unit(a ^ c), unit(b ^ c)), mul(unit(a), unit(b)))


def verify(target, row, den, coeff):
    assert type(den) is int and den > 0
    total = [0] * len(target)
    for i, a in coeff:
        assert type(i) is int and i >= 0 and type(a) is int and a > 0
        for j, x in enumerate(row(i)):
            total[j] += a * x
    assert total == [den * x for x in target]


def check_signed(data):
    profiles = [b for b in monotone(4) if not (b & 1) and b >> 15]
    assert len(profiles) == 166
    base = base_rows()
    counts = Counter()
    for g, proofs in zip(MASTERS, data, strict=True):
        assert [p[0] for p in proofs] == profiles
        for b, typ, den, coeff in proofs:
            s = tuple(2 * (b >> x & 1) - 1 for x in U)
            R = base + [unit(x * s[x - 1]) for x in U]
            counts[typ] += 1
            if typ == 'L':
                verify(g, R.__getitem__, den, coeff)
                continue
            assert typ == 'Q'
            R.append(tuple(-x for x in g))
            pairs = [(x, y) for i, x in enumerate(R) for y in R[i:]]
            extra = list(product_rows(s))

            def qrow(i):
                return mul(*pairs[i]) if i < len(pairs) else extra[i - len(pairs)]

            verify(tuple(-x for x in mul(g, g)), qrow, den, coeff)
    assert counts == {'L': 469, 'Q': 29}
    print("Signed tests verified. 469 linear and 29 quadratic identities.")
    for g in MASTERS:
        base.extend(sorted(set(perm_images(g))))
    assert len(base) == 116
    return base

# Five-point profiles. The two tuples index the values 1/2 and 1.
ONES = (13, 14, 15, 19, 22, 23, 25, 27, 29, 30, 31)
PROFILES = [((3, 5, 7, 10, 11, 21, 26), ONES),
            ((3, 5, 7, 10, 11, 21, 26, 28), ONES)]


def half_values(free):
    """Enumerate even redundant half-integral points for order and disjointness."""
    def visit(values):
        if len(values) == len(free):
            yield dict(zip(free, values, strict=True))
            return
        b = free[len(values)]
        earlier = list(zip(free, values))
        lower = max((v for a, v in earlier if a & b == a), default=0)
        upper = min((2 - v for a, v in earlier if not (a & b)), default=2)
        for v in range(lower, upper + 1):
            yield from visit(values + [v])
    assert free == sorted(set(free)) and 0 not in free
    yield from visit([])


def check_projection(data, rows):
    seen = set()
    for half, ones in PROFILES:
        h = [1 if x in half else 2 if x in ones else 0 for x in range(32)]
        assert all(h[x] <= h[x | y] for x in range(32) for y in range(32))
        assert all(h[x] + h[31 ^ x] <= 2 for x in range(32))
        free = [x for x in U if h[x] < h[x + 16]]
        assert h[0] == h[16] == 0
        n = 0
        for p in half_values(free):
            g = tuple(2 * h[x] + p.get(x, 0) * (h[x + 16] - h[x]) for x in U)
            key = ''.join(map(str, g))
            den, coeff = data[key]
            verify(g, rows.__getitem__, den, coeff)
            seen.add(key)
            n += 1
        print("Four-mark projections checked for", half, "with", n, "tables.")
    assert len(seen) == 139 and seen == set(data)


def colourable(vertices):
    """Equal colours for comparable vertices, opposite colours for disjoint ones."""
    colours = {}
    for r in vertices:
        if r in colours:
            continue
        todo = [r]
        colours[r] = 0
        while todo:
            a = todo.pop()
            for b in vertices:
                if a & b in (a, b):
                    new = colours[a]
                elif not (a & b):
                    new = 1 - colours[a]
                else:
                    continue
                if b in colours:
                    if colours[b] != new:
                        return False
                else:
                    colours[b] = new
                    todo.append(b)
    return True


def flexible(family, t):
    return sorted(x ^ t for x in family if x & t and x ^ t not in family)


def relabel(sets, p):
    return tuple(sorted(p[x] for x in sets))


def canonical5(half, ones):
    return min((relabel(half, p), relabel(ones, p)) for p in
               map(images, permutations(range(5))))


def verify_eight(family):
    # Drop label 4 (mask 8) in the displayed orbit representatives.
    t = 8
    def fold(x):
        assert not x & t
        return (x & 7) + ((x >> 4) << 3)

    fixed = {fold(x) for x in family if not x & t}
    free = sorted(fold(x) for x in flexible(family, t))
    count = 0
    seen = set()
    for v in half_values(free):
        half = {x for x in v if v[x] == 1}
        if colourable(half):
            continue
        ones = fixed | {x for x in v if v[x] == 2}
        profile = canonical5(half, ones)
        assert profile in PROFILES
        seen.add(PROFILES.index(profile))
        count += 1
    print("Eight-triple orbit. Uncoloured tables", count, "profile IDs", sorted(seen))
    assert seen

BITS = [1 << i for i in range(6)]
PAIRS = sorted(x + y for x, y in combinations(BITS, 2))
TRIPLES = [sum(t) for t in combinations(BITS, 3)]
OPTIONS = [(x, 63 ^ x, 0) for x in TRIPLES if x < 32]


def orbit_reps():
    perms = [images(p) for p in permutations(range(6))]
    seen = set()
    assert len(OPTIONS) == 10
    for pick in product(*OPTIONS):
        H = tuple(sorted(x for x in pick if x))
        if H in seen:
            continue
        orbit = [relabel(H, p) for p in perms]
        seen.update(orbit)
        stab = [p for p, h in zip(perms, orbit, strict=True) if h == H]
        # A missing quadruple corresponds to a pair hitting each accepted triple.
        eligible = [x for x in PAIRS if all(x & t for t in H)]
        used = set()
        for mask in range(1 << len(eligible)):
            Q = tuple(x for j, x in enumerate(eligible) if mask >> j & 1)
            if Q in used:
                continue
            variants = {relabel(Q, p) for p in stab}
            assert not variants.intersection(used)
            used.update(variants)
            yield H, Q, (720 // len(stab)) * len(variants)
        assert len(used) == 1 << len(eligible)
    assert len(seen) == 3 ** 10


def labels(masks):
    return ' '.join(''.join(str(i + 1) for i in range(6) if x >> i & 1)
                    for x in masks)


def classify():
    counts = Counter()
    failed = []
    for H, Q, size in orbit_reps():
        family = (set(H) | {63 ^ x for x in PAIRS if x not in Q}
                  | {63 ^ x for x in BITS} | {63})
        counts['labelled'] += size
        counts['orbits'] += 1
        if any(colourable(flexible(family, t)) for t in BITS):
            continue
        counts['uncoloured'] += size
        counts['hard'] += 1
        print("Orbit size", size, "H", labels(H), "Q", labels(Q) or "-")
        if len(H) == 8:
            verify_eight(family)
        else:
            failed.append((labels(H), labels(Q), size))
    assert counts == {'labelled': 1278686, 'orbits': 3023, 'uncoloured': 522, 'hard': 5}
    assert failed == [
        ('123 124 135 245 345 236 146 346 156 256', '', 12),
        ('123 124 135 245 236 146 346 156 256', '', 120),
        ('123 145 246 356', '34 25 16', 30)]
    print("Checked 1,278,686 labelled rules in 3,023 orbits.")
    print("Sent to the design and Pasch checks", sum(x[-1] for x in failed),
          "labelled rules in", len(failed), "orbits.")



TEN = (7, 11, 21, 26, 28, 38, 41, 44, 49, 50)
X = 28                       # 345
Y = 63 ^ X                   # 126
NINE = tuple(x for x in TEN if x != X)
M = range(1, 64)


def top(h):
    return {s for s in M if s.bit_count() >= 4} | set(h)


def check_down(h):
    """Non-colourable half-tables for the two nearly balanced designs."""
    f = top(h)
    count = 0
    for j in BITS:
        free = flexible(f, j)
        for a in half_values(free):
            if colourable([x for x in a if a[x] == 1]):
                continue
            down_pairs = [x for x in a if a[x] == 0 and x.bit_count() == 2]
            assert len(down_pairs) <= 2
            up = {x for x in a if a[x] == 2}
            assert up <= ({X} if h == NINE else set())
            for s in a:
                if a[s] != 0 or s.bit_count() != 3:
                    continue
                inside = [t for t in h if t & (s | j) == t]
                assert len(inside) >= (2 if h == TEN else 1)
                assert all(t & j and a[t ^ j] == 0 for t in inside)
            # Every choice of positive upper masses that could arise in (14).
            down = [s for s in a if a[s] == 0 and s.bit_count() == 3]
            for mask in range(1, 1 << len(down)):
                remove = {s | j for bit, s in enumerate(down) if mask >> bit & 1}
                incident = {t for t in h if any(t & d == t for d in remove)}
                rest = f - remove - incident
                assert 7 <= len(set(h) - incident) <= 8
                assert all(x | i in rest for x in rest for i in BITS)
            count += 1
    print(len(h), "triples. Verified all", count, "uncoloured half-tables.")
    assert all(sum(s & d == s for s in h) >= (2 if h == TEN else 1)
               for d in M if d.bit_count() == 4)
    assert all(any(s & p == p for s in h) for p in PAIRS)


def check_design():
    for t in TEN:
        swap = top(TEN) - {t} | {63 ^ t}
        assert any(colourable(flexible(swap, j)) for j in BITS)
    assert all(sum(t & p == p for t in TEN) == 2 for p in PAIRS)
    f = top(TEN)
    assert all((x in f) != (63 ^ x in f) for x in range(64))
    for x in range(64):
        c = x.bit_count() - sum(x ^ j in f for j in BITS)
        assert c == int(x.bit_count() == 1) - int(x.bit_count() == 5)
    for e in PAIRS:
        if e & X == e:
            assert sum(t & e == e for t in NINE) == 1
    check_down(TEN)
    check_down(NINE)


def signed_form(row, active):
    return {s: row[abs(s)] * (1 if s > 0 else -1)
            for s in active if row[abs(s)]}


def product_poly(a, b):
    result = Counter()
    for x, r in a.items():
        for y, s in b.items():
            result[tuple(sorted((x, y)))] += r * s
    return result


def signed_terms(kind, a, b, forms):
    assert type(a) is int and type(b) is int
    if kind == 0:
        assert a >= 0 and b >= 0
        return product_poly(forms[a], forms[b])
    assert a in M and b in M and 0 < a & b < min(a, b)
    if kind == 1:
        return {(-(a & b), a | b): 1, (-a, b): -1}
    assert kind == 2
    return {(-(a & ~b), -(b & ~a)): 1, (-a, -b): -1}


def check_identity(f, active, forms, proof):
    # Expand the group average as a literal sum over permutations.
    syms = [p for p in map(images, permutations(range(6)))
            if {p[x] for x in f} == f]
    syms = [p for p in syms
            if {p[x] if x > 0 else -p[-x] for x in active} == set(active)]
    assert syms
    den, terms = proof
    assert type(den) is int and den > 0
    total = Counter()
    # Add den times the square of the purported negative score.
    for pair, v in product_poly(forms[0], forms[0]).items():
        total[pair] += den * v
    for factor, kind, j, k in terms:
        assert type(factor) is int and factor > 0 and type(kind) is int
        for pair, value in signed_terms(kind, j, k, forms).items():
            total[tuple(sorted(pair))] += factor * value
    symmetrised = Counter()
    available = set(active)
    for (a, b), coeff in total.items():
        if not coeff or a not in available or b not in available:
            continue
        # Opposite parts vanish whenever the positive mask is below the negative.
        if a < 0 < b and b & -a == b:
            continue
        for p in syms:
            u, v = (p[x] if x > 0 else -p[-x] for x in (a, b))
            symmetrised[tuple(sorted((u, v)))] += coeff
    assert not any(symmetrised.values())
    print("Symmetry group of order", len(syms), "checked", len(terms),
          "quadratic terms with denominator", den)


def check_nine(proof):
    f = top(NINE)
    # Negative accepted triples force all of their subsets negative.
    # Positive 345 and 126 force all of their supersets positive.
    neg = {s for s in M if any(s & t == s for t in NINE)}
    pos = {s for s in M if s & X == X or s & Y == Y}
    assert not neg & pos
    active = [-s for s in M if s not in pos] + [s for s in M if s not in neg]
    score = Counter(f)
    rows = [Counter({x: -1 for x in f})]
    rows.extend(Counter(s for s in M if s & j) for j in BITS)
    for j in BITS:
        delta = score.copy()
        delta.subtract(s for s in M if s ^ j in f)
        rows.append(delta)
    for t in NINE:
        e = t & X
        if e.bit_count() == 2:
            rows.append(Counter({e: -1, X: -1}))
            drop = score.copy()
            drop.subtract([t, X | t])
            rows.append(drop)
    rows.append(score + Counter([Y]))
    assert len(rows) == 20
    forms = [signed_form(r, active) for r in rows] + [{s: 1} for s in active]
    check_identity(f, active, forms, proof)



PASCH = (7, 25, 42, 52)
BLOCKS = (12, 18, 33)
PF = top(PASCH) - {63 ^ q for q in BLOCKS}


def check_neighbourhood():
    """Check the elementary edits and the unique uncoloured projection."""
    def simple(f):
        assert all(x & y for x in f for y in f)
        assert all(x | j in f for x in f for j in BITS)
        assert any(colourable(flexible(f, j)) for j in BITS)

    for t in PASCH:
        optional = sorted({t | j for j in BITS if not (j & t)})
        assert len(optional) == 3 and set(optional) <= PF
        for m in range(8):
            f = PF - {t} - {s for i, s in enumerate(optional) if m >> i & 1}
            simple(f)
            simple(f | {63 ^ t})
    for q in BLOCKS:
        d = 63 ^ q
        optional = [x for x in TRIPLES if x & d == x]
        assert len(optional) == 4
        for m in range(16):
            f = PF | {d} | {s for i, s in enumerate(optional) if m >> i & 1}
            simple(f)
    for j in BITS:
        n = 0
        free = flexible(PF, j)
        for a in half_values(free):
            if not colourable([x for x in free if a[x] == 1]):
                assert all(a[x] == 1 for x in free)
                n += 1
        assert n == 1
    group = [p for p in map(images, permutations(range(6))) if {p[x] for x in PF} == PF]
    assert len(group) == len({tuple(p[t] for t in PASCH) for p in group}) == 24
    print("Pasch edits, six projections and all 24 triple permutations checked.")


def check_pasch(proofs):
    check_neighbourhood()
    assert len(proofs) == 5
    for k, proof in enumerate(proofs):
        # The first k complementary triples have nonnegative signed mass.
        lower = list(PASCH) + [63 ^ t for t in PASCH[k:]]
        upper = [63 ^ q for q in BLOCKS] + [63 ^ t for t in PASCH[:k]]
        neg = {s for s in M if any(s & a == s for a in lower)}
        pos = {s for s in M if any(s & a == a for a in upper)}
        assert not neg & pos
        active = [-s for s in M if s not in pos] + [s for s in M if s not in neg]
        score = Counter(PF)
        rows = [Counter({x: -1 for x in PF})]
        rows.extend(Counter(s for s in M if s & j) for j in BITS)
        for j in BITS:
            delta = score.copy()
            delta.subtract(s for s in M if s ^ j in PF)
            rows.append(delta)
        forms = [signed_form(r, active) for r in rows]

        def linear(base, plus, minus):
            r = Counter(base)
            r.update(x for x in plus if x in active)
            r.subtract(x for x in minus if x in active)
            return dict(r)

        f = signed_form(score, active)
        for a in PASCH:
            charges = [a - 63] + [a | j for j in BITS if not a & j]
            forms.append(linear(f, [-a], charges))
        for q in BLOCKS:
            d = 63 ^ q
            forms.append(linear(f, [d], [-s for s in TRIPLES if s & d == s]))
        for q in BLOCKS:
            for j in BITS:
                if j & q:
                    continue
                common = Counter(s for s in M if s & j and s & q)
                forms.append(signed_form(common, active))
        for i, j in enumerate(BITS):
            charges = []
            for s in flexible(PF, j):
                if s in neg:
                    charges.append(s | j)
                if s | j in pos:
                    charges.append(-s)
            forms.append(linear(forms[7 + i], [], charges))
        assert len(forms) == 38
        if k == 4:
            forms.append(signed_form(Counter(s for s in M if s & 5 == 5), active))
        forms.extend({s: 1} for s in active)
        check_identity(PF, active, forms, proof)


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("six-certs.json").read_text("ascii"))
    rows = check_signed(data["signed"])
    check_projection(data["projection"], rows)
    classify()
    check_design()
    check_nine(json.loads(Path(__file__).with_name('nine.json').read_text('ascii')))
    check_pasch(json.loads(Path(__file__).with_name('pasch.json').read_text('ascii')))
    print("PASS. All certificates and all six-mark cases checked.")
