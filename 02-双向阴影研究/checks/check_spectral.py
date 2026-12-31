"""Independent exact checks for the product theorem in separated-marks.tex.

This program uses the multilinear expansion on the positive bits and on
the negative bits. It never forms the ternary state space or conditional
expectation tables. It requires Python 3.10+ and no external packages.
"""

from hashlib import sha256
from math import factorial, prod


def exact(a, b):
    q, r = divmod(a, b)
    assert not r
    return q


def relevant_rules(r):
    # Generate monotone functions by splitting into two ordered slices.
    rules = [0, 1]
    for k in range(r):
        shift = 1 << k
        rules = [a | (b << shift) for a in rules for b in rules if not a & ~b]
    n = 1 << r
    for f in sorted(rules):
        bits = [(f >> x) & 1 for x in range(n)]
        # For an increasing rule, exclusion of complementary pairs suffices.
        if any(bits[x] and bits[n-1-x] for x in range(n)):
            continue
        if not all(any(bits[x] != bits[x | (1 << i)] for x in range(n)) for i in range(r)):
            continue
        # Mobius transform, giving the coefficients of the multilinear polynomial.
        coeff = bits.copy()
        for i in range(r):
            for x in range(n):
                if x & (1 << i):
                    coeff[x] -= coeff[x ^ (1 << i)]
        yield f, bits, coeff


def products(values):
    return [prod(v for i, v in enumerate(values) if mask & (1 << i))
            for mask in range(1 << len(values))]


def check(r, rules, first, second):
    # Probabilities are num[i]/den[i]. All biased variables occur first.
    num = [first[0], second[0]] + [1]*(r-2)
    den = [first[1], second[1]] + [2]*(r-2)
    biased = [p*2 < q for p, q in zip(num, den)]
    assert all(0 < 2*p <= q for p, q in zip(num, den))
    assert sum(biased) <= 2 and biased == sorted(biased, reverse=True)
    n = 1 << r
    full = n-1
    a = products(num)
    b = products(den)
    c = products([q-p for p, q in zip(num, den)])
    D = b[full]
    mu = [a[x]*c[full-x] for x in range(n)]
    assert sum(mu) == D
    fair_mask = full ^ ((1 << sum(biased))-1)
    scale = factorial(r-sum(biased))
    idx = [[i for i in range(r) if x & (1 << i)] for x in range(n)]
    rows = []
    for R in range(1, n):
        # Derivative E Delta_R f multiplied by D / b[R].
        row = [(T, a[T ^ R]*b[full ^ T]) for T in range(n) if (T & R) == R]
        norm = 2*(a[R]*c[R] - (-1)**R.bit_count()*a[R]**2)
        # Each component is charged to the last coordinate revealed.
        # Fair coordinates are revealed in a uniformly random order.
        recipients = idx[R & fair_mask] or [idx[R][-1]]
        rows.append((row, norm*exact(scale, len(recipients)), recipients))

    digest = sha256()
    for f, bits, coeff in rules:
        credit = [0]*r
        for row, norm, recipients in rows:
            slope = sum(coeff[T]*mult for T, mult in row)
            delta = norm*slope*slope
            for i in recipients:
                credit[i] += delta
        base = sum(mu[x]*bits[x] for x in range(n))
        assert min(credit) > 0 and sum(credit) == 2*D*scale*base
        digest.update((str(f)+' '+str(credit)+'\n').encode())
        dual = all(bits[x]+bits[full-x] == 1 for x in range(n))
        for T in range(1, n):
            lift = sum(mu[x]*bits[x | T] for x in range(n))
            cost = sum(exact(credit[i]*(den[i]-num[i]), num[i]) for i in idx[T])
            gap = 2*D*scale*(lift-base) - cost
            equality = T == full and not any(biased) and dual
            assert gap >= 0 and (gap == 0) == equality, (r, num, den, f, T)
    print(r, first, second, len(rules)*(n-1), digest.hexdigest(), flush=True)
    return len(rules)*(n-1)


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    original = [((1, p), (1, q)) for p, q in
                [(2, 2), (3, 2), (7, 2), (3, 3), (7, 3), (11, 7)]]
    additional = [((2, 5), (3, 7)), ((3, 7), (2, 5)), ((49, 100), (11, 25))]
    counts = [0, 0]
    print('r, p1, p2, tests, SHA-256 of sorted rule IDs and scaled credit vectors')
    for r in range(2, 6):
        rules = list(relevant_rules(r))
        assert len(rules) == (1, 5, 50, 2330)[r-2]
        for j, pairs in enumerate((original, additional)):
            counts[j] += sum(check(r, rules, p, q) for p, q in pairs)
    print('Original cases:', counts[0], 'Additional cases:', counts[1])
    print('PASS:', sum(counts), 'exact inequalities and equality checks.')


if __name__ == '__main__':
    main()
