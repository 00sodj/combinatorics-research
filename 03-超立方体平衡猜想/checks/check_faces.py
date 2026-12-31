"""Second exact count via Q3 x Q_{d-3}; no orbit tables or first method imported.

For Q6, the graph between even and odd *prefixes* is K_{4,4} minus
a matching. Given the four even-prefix masks, each odd-prefix face
avoids three of them. Their order no longer matters in the product.
Use integer packing to multiply bivariate polynomials exactly.
"""
from itertools import combinations_with_replacement
from collections import Counter
from math import factorial, prod
from pathlib import Path
import json


def compute(d):
    assert d in (4, 5, 6)
    width = (1 << (d-1)) + 1
    block = (1 << d) + 1  # every coefficient is at most 2^(2^d)
    half = 1 << (d-4)
    ec = 0b01101001  # even suffixes 000,011,101,110
    oc = 255 ^ ec
    # In Q3, a mixed set is a single pair of opposite corners.
    masks = [x for x in range(256)
             if not x & oc or not x & ec or x in {(1 << j) | (128 >> j) for j in range(4)}]
    assert len(masks) == 35
    def code(x, reverse):
        i, j = (x & ec).bit_count(), (x & oc).bit_count()
        return block * ((j*width+i) if reverse else (i*width+j))
    poly = [sum(1 << code(x, True) for x in masks if not x & forbidden)
            for forbidden in range(256)]
    even_bits = {x: code(x, False) for x in masks}
    packed = cases = mass = 0
    for choice in combinations_with_replacement(masks, half):
        ways = factorial(half) // prod(factorial(t) for t in Counter(choice).values())
        cases += 1
        mass += ways
        if d == 6:
            a, b, c, e = choice
            term = (poly[b|c|e] * poly[a|c|e]) * (poly[a|b|e] * poly[a|b|c])
        elif d == 5:
            a, b = choice
            term = poly[a|b] ** 2
        else:
            term = poly[choice[0]]
        packed += (ways*term) << sum(even_bits[x] for x in choice)
    assert mass == 35 ** half
    coeffs = []
    for _ in range(width):
        row = []
        for _ in range(width):
            row.append(packed % (1 << block))
            packed >>= block
        coeffs.append(row)
    assert packed == 0
    print(f'Q{d} via Q3 faces: {cases} multisets, {mass} ordered choices, {width**2} coefficients.')
    return coeffs


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Do not use -O')
    tables = json.loads(Path(__file__).with_name('cube-counts.json').read_text(encoding='utf8'))
    for dim in (4, 5, 6):
        assert compute(dim) == tables[str(dim)]
    print('PASS: independent face products match all 1,459 parity coefficients on Q4 to Q6.')
