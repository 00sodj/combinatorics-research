"""Second finite verification of Common mixtures from at most six prescribed prefixes.

Python 3.10+, only the standard library. Never imports the original verifier.
The three certificate files can be beside this script or in ../sixmarks.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")


def read(name):
    here = Path(__file__).resolve().parent
    where = here / name
    if not where.is_file():
        where = here.parent / "sixmarks" / name
    return json.loads(where.read_text("ascii"))


def cells(word):
    while word:
        low = word & -word
        yield low.bit_length() - 1
        word ^= low


def word(sets):
    return sum(1 << s for s in set(sets))


def patterns(strings):
    return {sum(1 << (int(k) - 1) for k in t) for t in strings.split()}


def all_maps(n):
    for labels in permutations(range(n)):
        p = [0] * (1 << n)
        for i in range(1, 1 << n):
            k = i & -i
            p[i] = p[i - k] | (1 << labels[k.bit_length() - 1])
        yield tuple(p)


def action(p, f):
    return word(p[x] for x in cells(f))


GROUP = tuple(all_maps(6))
ALL = range(1, 64)
ONES = [1, 2, 4, 8, 16, 32]
PAIR = [x for x in ALL if x.bit_count() == 2]
TRI = [x for x in ALL if x.bit_count() == 3]
QUAD = [x for x in ALL if x.bit_count() == 4]
STAR = {b: word(x for x in ALL if x & b) for b in ONES}
TOP = word(x for x in ALL if x.bit_count() >= 4)
TEN = TOP | word(patterns("123 124 135 245 345 236 146 346 156 256"))
A, AC = 28, 35
NINE = TEN ^ (1 << A)
EIGHT = NINE ^ word(patterns("245"))
EIGHT_Q = EIGHT ^ word(patterns("2345"))
HP = [7, 25, 42, 52]
PAIRS_P = [12, 18, 33]
PASCH = (TOP | word(HP)) ^ word(63 ^ s for s in PAIRS_P)
HARD = (TEN, NINE, EIGHT, EIGHT_Q, PASCH)
EQ = [word(y for y in ALL if x & y in (x, y)) for x in range(64)]
OP = [word(y for y in ALL if x & y == 0) for x in range(64)]


@lru_cache(maxsize=None)
def two_colours(f):
    """Grow forced colour classes as bit sets."""
    while f:
        plus = f & -f
        minus = done = 0
        while (plus | minus) != done:
            todo = (plus | minus) & ~done
            v = todo & -todo
            k = v.bit_length() - 1
            a, b = EQ[k] & f, OP[k] & f
            if v & plus:
                plus |= a
                minus |= b
            else:
                plus |= b
                minus |= a
            if plus & minus:
                return False
            done |= v
        f ^= done
    return True


def movable(f, b):
    return ((f & STAR[b]) >> b) & ~f


def easy(f):
    for b in ONES:
        if two_colours(movable(f, b)):
            return True
    return False


def classify():
    """Walk through every labelled family. Independently count orbits by Burnside."""
    low = [x for x in TRI if x & 1]
    hit = {x: word(s for s in QUAD if s & x == x) for x in TRI}
    quadmask = word(QUAD)
    count = 0
    exceptions = set()
    unlabelled_data = []

    for choices in product((-1, 0, 1), repeat=len(low)):
        h = taken = 0
        for s, c in zip(low, choices):
            if c:
                t = s if c == 1 else 63 ^ s
                h |= 1 << t
                taken |= hit[t]
        free = quadmask ^ taken
        unlabelled_data.append((h, free))
        removed = free
        while True:
            f = (TOP ^ removed) | h
            count += 1
            if not easy(f):
                exceptions.add(f)
            if not removed:
                break
            removed = (removed - 1) & free
    assert len(unlabelled_data) == 59049 and count == 1278686
    orbits = [{action(p, f) for p in GROUP} for f in HARD]
    assert [len(o) for o in orbits] == [12, 120, 180, 180, 30]
    assert exceptions == set().union(*orbits) and len(exceptions) == 522

    def decompose(p, domain):
        left = set(domain)
        while left:
            walk = {left.pop()}
            y = p[next(iter(walk))]
            while y in left:
                walk.add(y)
                left.remove(y)
                y = p[y]
            yield word(walk)

    classes = Counter()
    reps = {}
    for p in GROUP:
        shape = tuple(sorted(t.bit_count() for t in decompose(p, ONES)))
        reps[shape] = p
        classes[shape] += 1
    assert len(classes) == 11
    fix_sum = 0
    for shape, p in reps.items():
        threes = list(decompose(p, TRI))
        fours = list(decompose(p, QUAD))
        fixed = 0
        for h, free in unlabelled_data:
            if any(0 < h & c < c for c in threes):
                continue
            assert not any(0 < free & c < c for c in fours)
            fixed += 2 ** sum(bool(c & free) for c in fours)
        fix_sum += classes[shape] * fixed
    assert fix_sum == 3023 * factorial(6)
    print("Direct enumeration:", count, "labelled families,", len(exceptions), "exceptions.")
    print("Orbit count by Burnside:", fix_sum, "/ 720 = 3023.")
    return exceptions


def half_tables(free):
    """Support and one-set are nested upsets of the flexible positions."""
    upper = {s: word(t for t in cells(free) if s & t == s) for s in cells(free)}

    def upset(mask):
        return all(upper[x] & mask == upper[x] for x in cells(mask))

    supp = free
    while True:
        if upset(supp):
            choose = word(x for x in cells(supp) if not (OP[x] & supp))
            ones = choose
            while True:
                if upset(ones):
                    yield supp ^ ones, ones
                if not ones:
                    break
                ones = (ones - 1) & choose
        if not supp:
            break
        supp = (supp - 1) & free


def admissible(f):
    return all((1 << (63 ^ x)) & f == 0 and
               all(f >> (x | b) & 1 for b in ONES) for x in cells(f))


def verify_edits(hard):
    for f, expected in ((TEN, 96), (NINE, 126), (PASCH, 6)):
        count = 0
        for b in ONES:
            free = movable(f, b)
            for half, ones in half_tables(free):
                if two_colours(half):
                    continue
                count += 1
                if f == PASCH:
                    assert half == free
                    continue
                assert ones in ((0, 1 << A) if f == NINE else (0,))
                down = set(cells(free ^ (half | ones)))
                pairs = {x for x in down if x in PAIR}
                triples = {x for x in down if x in TRI}
                assert pairs | triples == down and len(pairs) <= 2
                incident = {}
                for x in triples:
                    rise = x | b
                    incident[x] = {t for t in TRI if f >> t & 1 and rise & t == t}
                    assert len(incident[x]) >= (2 if f == TEN else 1)
                    assert all(t & b and (t ^ b) in pairs for t in incident[x])
                for k in range(1, len(triples) + 1):
                    for drop in combinations(triples, k):
                        inc = set().union(*(incident[x] for x in drop))
                        g = f ^ word(x | b for x in drop) ^ word(inc)
                        assert admissible(g) and (g & word(TRI)).bit_count() in (7, 8)
                        assert g not in hard or (g & word(TRI)).bit_count() == 8
        assert count == expected
    assert all(sum(TEN >> (x ^ b) & 1 for b in ONES) ==
               x.bit_count() - (x in ONES) + (63 ^ x in ONES) for x in range(64))
    for f in (TEN, NINE):
        hh = list(cells(f & word(TRI)))
        assert all(any(t & u == u for t in hh) for u in PAIR)
        assert all(sum(t & u == t for t in hh) >= (2 if f == TEN else 1) for u in QUAD)
        for t in hh:
            g = f ^ (1 << t)
            assert admissible(g)
            if f == NINE:
                assert g not in hard or (g & word(TRI)).bit_count() == 8
            if f == TEN:
                swap = g | (1 << (63 ^ t))
                assert admissible(swap) and swap not in hard
    for e in PAIR:
        if e & A == e:
            candidates = [t for t in TRI if NINE >> t & 1 and t & e == e]
            assert len(candidates) == 1
            t, = candidates
            g = NINE ^ (1 << t) ^ (1 << (t | A))
            assert admissible(g) and (g & word(TRI)).bit_count() == 8
    assert NINE | (1 << AC) not in hard and admissible(NINE | (1 << AC))
    for t in HP:
        edits = [63 ^ t] + [q for q in QUAD if q & t == t]
        for k in range(len(edits) + 1):
            for chosen in combinations(edits, k):
                g = (PASCH ^ (1 << t)) ^ word(chosen)
                assert admissible(g) and g not in hard
    for q in PAIRS_P:
        edits = [t for t in TRI if not (t & q)]
        for k in range(5):
            for chosen in combinations(edits, k):
                g = PASCH | (1 << (63 ^ q)) | word(chosen)
                assert admissible(g) and g not in hard
    print("All projection edits, the sign test preceding (15), and the Pasch edits passed.")

# The tables in Section 11 are transcribed as rows in increasing subset-mask order.
FOUR = range(1, 16)
TARGETS = [
    (0, 0, 2, 0, 2, 0, 4, 0, 0, 2, 4, 2, 2, 2, 4),
    (0, 0, 1, 0, 2, 2, 4, 0, 2, 2, 4, 3, 3, 3, 4),
    (0, 0, 3, 0, 2, 2, 3, 0, 2, 2, 3, 0, 4, 4, 4),
]


def positive(d):
    return type(d) is int and d > 0


def linear_test(target, rows, d, coeff):
    assert positive(d)
    for j, c in coeff:
        assert positive(c) and type(j) is int and 0 <= j < len(rows)
    for k in range(15):
        assert d * target[k] == sum(rows[j][k] * c for j, c in coeff)


def quadratic_test(target, rows, d, coeff, sigma):
    """Evaluate the identity on all e_i+e_j. These determine a quadratic form."""
    assert positive(d)
    signed = rows + [tuple(-z for z in target)]
    products = list(combinations_with_replacement(range(len(signed)), 2))
    extra = []
    for a in FOUR:
        if sigma[a] > 0:
            continue
        for b in FOUR:
            v = a & b
            if v == 0 or v in (a, b):
                continue
            if sigma[b] > 0:
                assert sigma[v] < 0 and sigma[a | b] > 0
                extra.append((v, a | b, a, b))
            elif b > a:
                assert sigma[a ^ v] < 0 and sigma[b ^ v] < 0
                extra.append((a ^ v, b ^ v, a, b))
    for j, c in coeff:
        assert positive(c) and type(j) is int and 0 <= j < len(products) + len(extra)
    for i, k in combinations_with_replacement(FOUR, 2):
        mag = Counter([i, k])
        values = [r[i - 1] * sigma[i] + r[k - 1] * sigma[k] for r in signed]
        lhs = 0
        for j, c in coeff:
            if j < len(products):
                a, b = products[j]
                lhs += c * values[a] * values[b]
            else:
                a, b, u, v = extra[j - len(products)]
                lhs += c * (mag[a] * mag[b] - mag[u] * mag[v])
        assert lhs == -d * values[-1] ** 2


def check_four(data):
    profiles = []
    tests = []
    for t in product([0, 1], repeat=16):
        if t[0] or not t[15]:
            continue
        if any(t[x] > t[x | j] for x in FOUR for j in (1, 2, 4, 8)):
            continue
        profiles.append(word(x for x in FOUR if t[x]))
        if not any(t[x] and t[15 ^ x] for x in FOUR):
            tests.append(tuple(2 * t[x] for x in FOUR))
    assert len(profiles) == 166 and len(tests) == 80
    for p in all_maps(4):
        row = [0] * 15
        for v in patterns("12 23 34 123 234"):
            row[p[v] - 1] = 1
        for v in patterns("124 134 1234"):
            row[p[v] - 1] = 2
        if tuple(row) not in tests:
            tests.append(tuple(row))
    assert len(tests) == 92
    counts = Counter()
    for target, sheet in zip(TARGETS, data["signed"], strict=True):
        proof = {b: (kind, den, terms) for b, kind, den, terms in sheet}
        assert len(sheet) == len(proof) == len(profiles) and set(proof) == set(profiles)
        for b in profiles:
            sign = [1 if b >> i & 1 else -1 for i in range(16)]
            use = tests + [tuple(sign[i] if i == j else 0 for j in FOUR) for i in FOUR]
            kind, den, terms = proof[b]
            counts[kind] += 1
            if kind == "L":
                linear_test(target, use, den, terms)
            else:
                assert kind == "Q"
                quadratic_test(target, use, den, terms, sign)
    assert counts == {"L": 469, "Q": 29}
    for target in TARGETS:
        tests.extend(sorted({tuple(target[p[x] - 1] for x in FOUR) for p in all_maps(4)}))
    print("Four sites: 469 linear certificates and 29 quadratic forms at 120 probes each.")
    return tests


def check_five(proofs, tests):
    hh = word(patterns("12 13 123 24 124 135 245"))
    uu = word(patterns("134 234 125 235 145 1234 1235 1245 1345 2345 12345"))
    targets = [hh, hh | word(patterns("345"))]
    classes = [{(action(p, half), action(p, uu)) for p in all_maps(5)} for half in targets]

    def fold(table):
        return word((x % 8) + (x // 16) * 8 for x in cells(table))

    for family, expected in ((EIGHT, [0, 1]), (EIGHT_Q, [0])):
        free = movable(family, 8)
        fixed = family & ~STAR[8]
        seen = []
        for h, u in half_tables(free):
            if not two_colours(h):
                pair = fold(h), fold(u | fixed)
                hit = [i for i in range(2) if pair in classes[i]]
                assert len(hit) == 1
                seen.extend(hit)
        assert sorted(seen) == expected
    keys = set()
    for h, expected in zip(targets, [57, 139]):
        vals = [((h >> i) & 1) + 2 * ((uu >> i) & 1) for i in range(32)]
        assert vals[0] == vals[16] == 0
        free = word(i for i in FOUR if vals[i] < vals[i + 16])
        local = set()
        for half, one in half_tables(free):
            def value(i):
                pp = (half >> i & 1) + 2 * (one >> i & 1)
                return (2 - pp) * vals[i] + pp * vals[i | 16]

            target = tuple(value(i) for i in FOUR)
            code = "".join(map(str, target))
            linear_test(target, tests, *proofs[code])
            local.add(code)
        assert len(local) == expected
        keys.update(local)
    assert keys == set(proofs) and len(keys) == 139
    print("Five sites: all uncoloured tables and all 139 projection certificates checked.")

def quadratic_orbits(f, k, proof):
    """Collect coefficients by monomial orbit instead of expanding a group average."""
    hh = set(cells(f & word(TRI)))
    if k is None:
        lower = hh
        upper = {A, AC}
    else:
        lower = hh | {63 ^ s for s in HP[k:]}
        upper = {63 ^ q for q in PAIRS_P} | {63 ^ s for s in HP[:k]}
    neg = {x for x in ALL if any(x & t == x for t in lower)}
    pos = {x for x in ALL if any(x & t == t for t in upper)}
    assert not (neg & pos)
    atoms = [-x for x in ALL if x not in pos] + [x for x in ALL if x not in neg]
    known = set(atoms)
    autos = [p for p in GROUP if action(p, f) == f and
             {p[x] for x in neg} == neg and {p[x] for x in pos} == pos]
    assert len(autos) == (6 if k is None else (24, 6, 4, 6, 24)[k])
    if k == 0:
        assert len({tuple(p[t] for t in HP) for p in autos}) == 24

    # An atom +x means U_x and -x means N_x. Suppressed atoms are zero.
    def signed(x):
        return Counter({x: 1, -x: -1})

    def combine(terms):
        out = Counter()
        for c in terms:
            out.update(c)
        return out

    def linear(terms):
        return combine(signed(x) for x in terms)

    def minus(base, *costs):
        out = base.copy()
        for c in costs:
            out.subtract(c)
        return out

    F = linear(cells(f))
    tests = [minus(Counter(), F)] + [linear(cells(STAR[b])) for b in ONES]
    flips = [minus(F, linear(x ^ b for x in cells(f))) for b in ONES]
    tests.extend(flips)
    if k is None:
        for t in sorted(hh):
            e = t & A
            if e.bit_count() == 2:
                tests.append(minus(Counter(), signed(e), signed(A)))
                tests.append(minus(F, signed(t), signed(t | A)))
        tests.append(linear(list(cells(f)) + [AC]))
        assert len(tests) == 20
    else:
        for t in HP:
            cost = Counter({t - 63: 1, -t: -1})
            cost.update(q for q in QUAD if q & t == t)
            tests.append(minus(F, cost))
        for q in PAIRS_P:
            cost = Counter({63 ^ q: -1})
            cost.update(-s for s in TRI if not q & s)
            tests.append(minus(F, cost))
        for q in PAIRS_P:
            for b in ONES:
                if not q & b:
                    tests.append(linear(x for x in ALL if x & b and x & q))
        for b, flip in zip(ONES, flips):
            cost = Counter()
            for x in cells(movable(f, b)):
                if x in neg:
                    cost[x | b] += 1
                if x | b in pos:
                    cost[-x] += 1
            tests.append(minus(flip, cost))
        assert len(tests) == 38
        if k == 4:
            tests.append(linear(x for x in ALL if x & 5 == 5))
    tests.extend(Counter({a: 1}) for a in atoms)

    def image(p, x):
        return p[x] if x > 0 else -p[-x]

    @lru_cache(maxsize=None)
    def key(x, y):
        if x not in known or y not in known:
            return None
        if x < 0 < y and y & (-x) == y:
            return None
        return min(tuple(sorted((image(p, x), image(p, y)))) for p in autos)

    co = Counter()

    def record(x, y, coeff):
        if coeff:
            orbit = key(min(x, y), max(x, y))
            if orbit is not None:
                co[orbit] += coeff

    def expand(A1, A2, scale):
        for x, s in A1.items():
            if s and x in known:
                for y, t in A2.items():
                    record(x, y, scale * s * t)

    den, data = proof
    assert positive(den) and len(data) == (607 if k is None else (142, 617, 938, 586, 169)[k])
    expand(F, F, den)
    for scale, typ, r, s in data:
        assert positive(scale) and all(type(u) is int for u in (typ, r, s))
        if typ == 0:
            assert 0 <= r < len(tests) and 0 <= s < len(tests)
            expand(tests[r], tests[s], scale)
        else:
            assert r in ALL and s in ALL and 0 < r & s < min(r, s)
            if typ == 1:
                record(-(r & s), r | s, scale)
                record(-r, s, -scale)
            else:
                assert typ == 2
                record(-(r & ~s), -(s & ~r), scale)
                record(-r, -s, -scale)
    assert co and not any(co.values())
    print("Six-site identity", "nine" if k is None else f"Pasch {k}",
          "verified in", len(co), "monomial orbits.")


def main():
    verify_edits(classify())
    data = read("six-certs.json")
    check_five(data["projection"], check_four(data))
    quadratic_orbits(NINE, None, read("nine.json"))
    pasch = read("pasch.json")
    assert len(pasch) == 5
    for k, proof in enumerate(pasch):
        quadratic_orbits(PASCH, k, proof)
    print("PASS. Independent combinatorial and algebraic checks succeeded.")


if __name__ == "__main__":
    main()
