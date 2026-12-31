"""Exact verifier for a common linear choice of the block weights.

Python 3.10+ and the standard library suffice. Run "python check_linear.py"
to verify all supplied files, or pass a list of ranks such as "6 7 8".
The checker uses arbitrary precision integers and no linear program.
"""

from functools import lru_cache
from math import comb
from pathlib import Path
import gzip
import json
import sys


def file_for(m):
    return Path(__file__).with_name(f"linear-m{m}.json.gz")


@lru_cache(None)
def counts(m, k, ell):
    """Count paths from 2k to 2 ell, retaining the signs at odd times."""
    layer = m-k+ell
    state = {(0, 0): 1}
    for t in range(1, 2*m+1):
        nxt = {}
        for (old, mask), multiplicity in state.items():
            for up in (old, old+1):
                if not 0 <= layer-up <= 2*m-t:
                    continue
                bit = 1 << (t//2) if t%2 and 2*(k+up)>t else 0
                index = up, mask|bit
                nxt[index] = nxt.get(index, 0)+multiplicity
        state = nxt
    result = tuple(state.get((layer, mask),0) for mask in range(1<<m))
    if sum(result) != comb(2*m,layer):
        raise ValueError("Path count does not match layer size")
    return result


def tests(m):
    return [(k,ell) for k in range(m) for ell in range(m-k) if k+ell]


def target(m, k, ell, denominator, edges):
    high = counts(m,k,ell)
    coordinates = [
        sum(value for mask,value in enumerate(high) if mask>>i&1)
        for i in range(m)
    ]
    residual = [denominator*x for x in high]
    for mask,i,flow in edges:
        value = coordinates[i]*flow
        residual[mask] -= value
        residual[mask^(1<<i)] += value
    return residual


def verify(m):
    n = 1 << m
    with gzip.open(file_for(m), "rt", encoding="ascii") as source:
        denominator, edges, records = json.load(source)
    if type(denominator) is not int or denominator <= 0:
        raise ValueError("Invalid denominator")
    balance = [0]*n
    loads = [0]*m
    for mask,i,flow in edges:
        if not all(type(x) is int for x in (mask,i,flow)):
            raise ValueError("Non-integer flow data")
        if not (0<mask<n and 0<=i<m and mask>>i&1 and flow>0):
            raise ValueError("Invalid deletion")
        balance[mask] += flow
        balance[mask^(1<<i)] -= flow
        loads[i] += flow
    if loads != [denominator]*m:
        raise ValueError("The deletion map fails to reproduce the coordinates")
    base = counts(m,0,0)
    total = sum(base)
    for mask in range(1,n):
        if balance[mask]*total != 2*denominator*base[mask]:
            raise ValueError(f"Wrong flow divergence at mask {mask}")
    pending = set(tests(m))
    terms = 0
    for k,ell,proof in records:
        if type(k) is not int or type(ell) is not int or (k,ell) not in pending:
            raise ValueError("Unexpected or repeated test")
        pending.remove((k,ell))
        residual = target(m,k,ell,denominator,edges)
        forced = ((1<<k)-1) | (n - (1<<(m-ell)))
        required = set()
        for union in range(1,n):
            b = (union-1)&union
            while b:
                a = union^b
                if a<b and (not (a&forced) or not (b&forced) or union&forced==forced):
                    required.add((a,b))
                b = (b-1)&union
        for a,b,w in proof:
            if not all(type(x) is int for x in (a,b,w)):
                raise ValueError("Non-integer generator data")
            if not (0<a<b<n and a&b==0 and w>0):
                raise ValueError("Invalid disjoint-union generator")
            if (a,b) not in required:
                raise ValueError("Repeated or unallowed disjoint-union term")
            required.remove((a,b))
            residual[a|b] -= w
            residual[a] += w
            residual[b] += w
        if required:
            raise ValueError("Missing term in the strictness check")
        if any(residual[1:]):
            raise ValueError(f"Nonzero residual on the test {(k,ell)}")
        terms += len(proof)
    if pending:
        raise ValueError(f"{len(pending)} missing tests")
    print(f"m={m}: {len(edges)} deletion edges, {len(records)} tests, "
          f"{terms} disjoint-union terms", flush=True)
    counts.cache_clear()


if __name__ == "__main__":
    ranks = [int(x) for x in sys.argv[1:]]
    if not ranks:
        ranks = sorted(int(p.name.split(".")[0][8:]) for p in
                       Path(__file__).parent.glob("linear-m*.json.gz"))
        if not ranks:
            raise SystemExit("No linear certificates found")
    for rank in ranks:
        verify(rank)
    print("Every listed common linear map passed exact integer verification.")
