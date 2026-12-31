"""Integer verifier for linear gate obstructions.

Use Python 3.10 or newer. The file gate-duals.json.gz contains only lists
and integers. No solver data other than nonnegative multipliers are used.
"""
from functools import lru_cache
from math import comb, isqrt, lcm
from fractions import Fraction
from pathlib import Path
import gzip
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer(x, low, high=None):
    require(type(x) is int and low <= x and (high is None or x <= high),
            f"bad integer {x}")


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def N(m, k=0, l=0):
    return comb(2*m, m-k+l)


def prefix(k, T):
    """Count partial walks by number of up-steps, keeping marks T negative."""
    t = 0
    state = [1]
    for j in T:
        while t < 2*j-1:
            state = [a+b for a, b in zip([0]+state, state+[0])]
            t += 1
        # At mark j negativity means k + number of up-steps < j.
        state = state[:max(0, j-k)]
        if not state:
            break
    return t, state


@lru_cache(None)
def Q(m, k, l, T):
    """Unnormalized number of walks with no positive mark in T."""
    t, state = prefix(k, T)
    return sum(a*choose(2*m-t, m-k+l-i) for i, a in enumerate(state))


def reflected(m, T):
    return tuple(m+1-i for i in reversed(T))


def gate_case(m, edges):
    # Each edge uses the gate x_i OR(U) with i outside U.
    # The first list holds (k,l,z), the second (position,y).
    depths = set()
    for U, i, prices, nonneg in edges:
        require(U and sorted(set(U)) == U and i not in U, "bad edge")
        for j in U+[i]:
            integer(j, 1, m)
        for k, l, z in prices:
            integer(k, 0, m)
            integer(l, 0, m)
            integer(z, 1)
            require(m < 31 or k*l == 0, "mixed depth in a pure certificate")
            depths.add((k, l))
        for j, y in nonneg:
            integer(j, 1, m)
            integer(y, 1)
    scale = lcm(*(N(m, k, l) for k, l in depths))
    vectors = {}
    for k, l in depths:
        den = N(m, k, l)
        vectors[k, l] = [(den-Q(m,k,l,(j,)))*(scale//den)
                         for j in range(1, m+1)]

    coeff = {}
    def add(T, row, sign):
        U = reflected(m, T)
        if U < T:
            T = U
            row = row[::-1]
        v = coeff.setdefault(T, [0]*m)
        for j, x in enumerate(row):
            v[j] += sign*x

    Z = upper = tests = 0
    for U, i, prices, nonneg in edges:
        T = tuple(sorted(U+[i]))
        U = tuple(U)
        v = [0]*m
        for k, l, z in prices:
            p = vectors[k, l]
            for j in range(m):
                v[j] += z*p[j]
            # g = x_i + OR(U) - OR(T).
            upper += z*(p[i-1] - (Q(m,k,l,U)-Q(m,k,l,T))*(scale//N(m,k,l)))
            Z += z
            tests += 1
        for j, y in nonneg:
            v[j-1] -= y*scale
        add(T, v, 1)
        add(U, v, -1)

    require(Z > 0, "empty certificate")
    total = 0
    n = N(m)
    for T, v in coeff.items():
        mass = (len(T)-2)*n+2*Q(m,0,0,T)
        require(mass >= 0, "negative vertex mass")
        if T == reflected(m,T):
            twice_min = min(x+y for x,y in zip(v,v[::-1]))
        else:
            twice_min = 2*min(v)
        total += mass*twice_min
    gap = Fraction(total-2*n*upper, 2*n*scale*Z)
    require(gap > Fraction(1,5000), f"failed rank {m}")
    return gap, len(edges), tests


def single_prices(m, k):
    """Integer counts for all marks of a walk ending at height 2k."""
    b = [comb(2*m-1, m+k-1)]
    central = 1
    lifted = N(m, 0, k)
    for j in range(1, m):
        h = m-j
        central = central*2*(2*j-1)//j
        lifted = lifted*((h+1)**2-k*k)//(2*(h+1)*(2*h+1))
        step, rem = divmod(k*central*lifted, 2*h)
        require(not rem, "nonintegral step")
        b.append(b[-1]+step)
    require(b[-1] == N(m,0,k), "last mark not forced")
    return b


def window_case(m, L=(1,2,3,10)):
    # The first and reversed last windows are disjoint.
    t, d = prefix(0, L)
    require(t <= m and sum(d) == 116097, "window count")
    n = N(m)
    p = sum(x*choose(2*m-t, m-i) for i,x in enumerate(d))
    q = sum(x*y*choose(2*m-2*t, m-t-i+j)
            for i,x in enumerate(d) for j,y in enumerate(d))
    k = (isqrt(m)+1)//2
    v = N(m,0,k)
    b = single_prices(m,k)
    a = min(b)
    c = min(x+y for x,y in zip(b,b[::-1]))-2*a
    require(c > 0, "bad slope")
    g = c*(n-2*p+q)-2*a*(p-q)-n*sum(b[j-1]-a for j in L)
    result = Fraction(g, len(L)*n*v)
    require(result > Fraction(1,5000), f"failed window rank {m}")
    return result


def floor_decimal(x, digits=10):
    return '0.'+str((x.numerator*10**digits)//x.denominator).zfill(digits)


def main():
    path = Path(__file__).with_name('gate-duals.json.gz')
    cases = json.loads(gzip.decompress(path.read_bytes()))
    require([m for m,edges in cases] == list(range(24,89)), "rank list")
    records = {}
    for m,edges in cases:
        integer(m,24,88)
        records[m] = gate_case(m,edges)
        Q.cache_clear()
    for lo,hi in [(24,30),(31,88)]:
        ranks = range(lo,hi+1)
        val,m = min((records[j][0],j) for j in ranks)
        print(f"{lo}..{hi}   minimum at m={m}, rounded down to {floor_decimal(val)}")
        print("Edges",sum(records[j][1] for j in ranks),
              "positive test multipliers",sum(records[j][2] for j in ranks))
    val,m = min((window_case(j),j) for j in range(89,625))
    print(f"89..624   minimum at m={m}, rounded down to {floor_decimal(val)}")
    print("PASS. Each checked bound exceeds 1/5000 by exact arithmetic.")
    print("The manuscript covers all m >= 625 and the asymptotic estimates.")


if __name__ == '__main__':
    main()
