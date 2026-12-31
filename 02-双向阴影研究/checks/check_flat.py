"""Exact verification of flat-price disjoint-union certificates.

Python 3.10+, standard library only. Run "python check_flat.py" to verify
all supplied ranks, or give a list of ranks as command-line arguments.
No numerical LP software is invoked by this checker.
"""

from functools import lru_cache
from itertools import combinations
from math import comb, gcd, lcm
from pathlib import Path
import gzip
import json
import sys


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def primitive(vector):
    """Scale an integer vector to relatively prime entries, preserving sign."""
    g = gcd(*vector)
    return tuple(x // g for x in vector) if g else tuple(vector)


def flat_matrix(m):
    """The equations p_1=p_2=...=p_m for prices per set on the two axes."""
    first = [
        [k * choose(2*h, h-k) * choose(2*m-2*h, m-h) // h for k in range(1, m)]
        for h in range(1, m)
    ]
    return [a + [-v for v in b] for a, b in zip(first, first[::-1])]


def one_dimensional_kernel(rows):
    """Return a primitive kernel vector for full row rank, else None.

    The input has one more column than row. Only integer row operations
    and gcd normalizations are used.
    """
    n = len(rows)
    rows = list(rows)
    pivots = []
    for column in range(n+1):
        i = len(pivots)
        found = next((j for j in range(i, n) if rows[j][column]), None)
        if found is None:
            continue
        rows[i], rows[found] = rows[found], rows[i]
        pivot = rows[i]
        for j in range(i+1, n):
            if rows[j][column]:
                a, b = pivot[column], rows[j][column]
                rows[j] = primitive([a*x - b*y for x,y in zip(rows[j], pivot)])
        pivots.append(column)
    if len(pivots) != n:
        return None
    free = next(i for i in range(n+1) if i not in pivots)
    x = [0]*(n+1)
    x[free] = 1
    for pivot, row in reversed(list(zip(pivots, rows))):
        total = sum(a*b for a,b in zip(x,row))
        a = row[pivot]
        g = gcd(a, total)
        x = [v*(abs(a)//g) for v in x]
        x[pivot] = -(total//g)*(1 if a > 0 else -1)
    return primitive(x)


def rays(m):
    """Generate every primitive nonnegative extreme ray of the reduced cone.

    The reduced variables are b_1,...,b_{m-1}, c_1,...,c_{m-1}.
    The two singleton-depth-m rays are handled directly in the note.
    """
    matrix = flat_matrix(m)
    others = list(range(1,m-1)) + list(range(m,2*m-2))
    out = set()
    for extra in combinations(others, m-2):
        columns = (0, m-1) + extra
        small = [[row[j] for j in columns] for row in matrix]
        kernel = one_dimensional_kernel(small)
        if kernel is None or min(kernel) < 0:
            continue
        v = [0]*(2*m-2)
        for j,x in zip(columns,kernel):
            v[j] = x
        if not v[0] or not v[m-1] or gcd(*v) != 1:
            raise ValueError("Invalid ray normalization or support")
        if any(sum(a*b for a,b in zip(v,row)) != 0 for row in matrix):
            raise ValueError("Nonzero residual in a flatness equation")
        out.add(tuple(v))
    return sorted(out)


def reverse_prices(v):
    h = len(v)//2
    return v[h:]+v[:h]


def representatives(m):
    return [v for v in rays(m) if v <= reverse_prices(v)]


@lru_cache(None)
def path_counts(m,k,ell):
    """Independent step-by-step count, marking every odd time."""
    state = {(2*k, 0): 1}
    for t in range(1,2*m+1):
        updated = {}
        for (h, mask), count in state.items():
            for y in (h-1,h+1):
                if abs(y-2*ell) > 2*m-t:
                    continue
                sign = 1 << (t//2) if t%2 and y>0 else 0
                pair = (y, mask | sign)
                updated[pair] = updated.get(pair, 0)+count
        state = updated
    result = tuple(state.get((2*ell,i),0) for i in range(1<<m))
    if sum(result) != comb(2*m,m-k+ell):
        raise ValueError("Path count does not match its layer size")
    return result


@lru_cache(None)
def columns(m):
    base = path_counts(m,0,0)
    lower = [path_counts(m,k,0) for k in range(1,m)]
    upper = [path_counts(m,0,k) for k in range(1,m)]
    return base, tuple(zip(*lower,*upper))


def target(m,ray):
    """Return the primitive integer coefficient vector on nonempty sign sets."""
    base, high = columns(m)
    cost = [sum(a*b for a,b in zip(row,ray)) for row in high]
    c = sum(cost[1::2])
    for j in range(m):
        if sum(x for mask,x in enumerate(cost) if (mask >> j) & 1) != c:
            raise ValueError("Costs of the coordinates differ")
    count = sum(base)
    v = [count*cost[i] - 2*c*base[i] for i in range(1,1<<m)]
    return primitive(v)


def file_for(m):
    return Path(__file__).with_name(f"flat-m{m}.json.gz")


def verify(m):
    expected = set(rays(m))
    count = len(expected)
    records = terms = 0
    with gzip.open(file_for(m), "rt", encoding="ascii") as handle:
        for line in handle:
            law, denominator, proof = json.loads(line)
            if not all(type(x) is int for x in law):
                raise ValueError("Non-integer price")
            v = tuple(law)
            if v not in expected or v > reverse_prices(v):
                raise ValueError("Unexpected or repeated price vector")
            expected.discard(v)
            expected.discard(reverse_prices(v))
            if type(denominator) is not int or denominator <= 0:
                raise ValueError("Invalid denominator")
            residual = [denominator*x for x in target(m,v)]
            for a,b,w in proof:
                if not all(type(x) is int for x in (a,b,w)):
                    raise ValueError("Non-integer generator data")
                if not (0 < a < b < (1<<m) and a & b == 0 and w>0):
                    raise ValueError("Invalid disjoint-union term")
                residual[(a|b)-1] -= w
                residual[a-1] += w
                residual[b-1] += w
            if any(residual):
                raise ValueError(f"Nonzero certificate residual for {v}")
            records += 1
            terms += len(proof)
    if expected:
        raise ValueError(f"{len(expected)} price rays missing")
    print(f"m={m}: {count} rays, {records} certificates, {terms} disjoint-union terms",flush=True)


if __name__ == "__main__":
    requested = [int(x) for x in sys.argv[1:]]
    if not requested:
        requested = sorted(int(p.name.split(".")[0][6:]) for p in
                           Path(__file__).parent.glob("flat-m*.json.gz"))
        if not requested:
            raise SystemExit("No certificate files found")
    for m in requested:
        verify(m)
    print("Every listed coefficient identity passed exact integer verification.")
