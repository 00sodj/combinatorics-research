"""Exact checks and queries for residue-profile.tex. Python 3 standard library.

    python -B check_residue.py
    python -B check_residue.py s r e [--minimum]

The optional deficit search can use up to binom(2r-1,r-1) residue tests.
A single zero-deficit query constructs only the requested residue and the
maximum digit vector. No search over labelled set families is used.
"""
from itertools import product
from math import comb, gcd
import sys


def parameters(r):
    if r < 2:
        raise ValueError("Require r >= 2. The unit-weight case r=1 is immediate.")
    # Every array has a dummy position 0. Layer positions are 1 through r.
    b = [0] + [comb(2*r-1, r-i) for i in range(1, r+1)]
    g = [0]
    for weight in b[1:]:
        g.append(gcd(g[-1], weight))
    q = [1, 1] + [g[i-1]//g[i] for i in range(2, r+1)]
    s_min = max(1+sum(d-1 for d in q), 2*r+(r-2).bit_length())
    return b, g, q, s_min


def caps(s, r):
    return [0] + [comb(2*s-2, s-i-1) for i in range(1, r+1)]


def dot(b, x):
    return sum(a*t for a, t in zip(b, x))


def term(n, d, t):
    return comb(n, d) - comb(n-t, d)


def polynomial(s, z):
    """Equation (2), read directly as a sum indexed by generators."""
    r = len(z)-1
    x = [0]*(r+1)
    marked = 0
    for i in range(r, 0, -1):
        for h in range(i, 0, -1):
            x[h] += term(s+i-marked, i-h+1, z[i])
        marked += z[i]
    return x


def decode(s, b, g, q, e):
    """Find the one digit vector of the requested residue, without a list."""
    r = len(q)-1
    z = [0]*(r+1)
    x = [0]*(r+1)
    weight = marked = 0
    for i in range(r, 1, -1):
        need = e-weight-b[i]*x[i]
        assert need % g[i] == 0
        if q[i] > 1:
            z[i] = need//g[i] * pow(b[i]//g[i], -1, q[i]) % q[i]
        for h in range(i, 0, -1):
            x[h] += term(s+i-marked, i-h+1, z[i])
        weight += b[i]*x[i]
        marked += z[i]
        assert (weight-e) % g[i-1] == 0
    return z, weight+b[1]*x[1]


def shadow(n, k, size):
    """Independent shadow evaluation by splitting on the first point."""
    result = 0
    while size and k:
        initial = comb(n-1, k-1)
        if size <= initial:
            k -= 1
        else:
            result += comb(n-1, k)
            size -= initial
        n -= 1
    return result + (n if size else 0)


def check_representatives(s, r):
    """Compare closed formulas with ordinary shadow recurrences."""
    b, g, q, s_min = parameters(r)
    assert s_min <= s and s_min <= 2*r*r
    c = caps(s, r)
    seen = {}
    for digits in product(*(range(d) for d in q)):
        x = polynomial(s, digits)
        assert x[r] == digits[r] and 0 <= x[r] <= c[r]
        for i in range(r, 1, -1):
            u = shadow(2*s-1, s-i, x[i])
            assert x[i-1] == u+digits[i-1]
            assert 0 <= x[i-1] <= c[i-1]
            jump = shadow(2*s-1, s-i, x[i]+1)-u
            assert jump == s+i-1-sum(digits[i:]) > digits[i-1]
        w = dot(b, x)
        residue = w % b[1]
        assert residue not in seen
        seen[residue] = w
        recovered, threshold = decode(s, b, g, q, residue)
        assert tuple(recovered) == digits and threshold == w
    assert len(seen) == b[1]
    top = dot(b, polynomial(s, [d-1 for d in q]))
    assert max(seen.values()) == top
    if r == 2:
        assert sorted(seen.values()) == [0, 3*s+4, 6*s+5]
    if r == 3:
        assert top-10 == 20*s*s+30*s-1
    return seen


def reachable(s, r):
    """All weights in (3), independent of digit or residue arguments.

    For fixed y_i, bit a records the existence of a valid suffix with total
    weight a. The transition takes a running union over permitted y_(i+1).
    """
    b = parameters(r)[0]
    c = caps(s, r)
    prev = [1 << t for t in range(c[r]+1)]
    for i in range(r-1, 0, -1):
        lower = [shadow(2*s-1, s-i-1, z) for z in range(c[i+1]+1)]
        assert lower == sorted(lower) and lower[-1] <= c[i]
        cur = []
        allowed = used = union = 0
        for t in range(c[i]+1):
            while used < len(prev) and lower[used] <= t:
                allowed |= prev[used]
                used += 1
            mask = allowed << (b[i]*t)
            if i > 1:
                cur.append(mask)
            else:
                union |= mask
        assert used == len(prev)
        prev = cur
    return union


def check_spectrum(s, r, table):
    b = parameters(r)[0]
    total = dot(b, caps(s,r))
    bits = reachable(s, r)
    assert bits.bit_length() == total+1
    flags = bits.to_bytes((total+8)//8, "little")
    last_missing = -1
    missing = 0
    for e in range(total, -1, -1):
        possible = bool((flags[e//8] >> (e % 8)) & 1)
        if possible:
            best = e
        else:
            missing += 1
            last_missing = max(last_missing, e)
        assert possible == (table[e % b[1]] <= e)
        # Equation (7), checking the entire minimum deficit function.
        next_weight = min(w+b[1]*max(0,(e-w+b[1]-1)//b[1])
                          for w in table.values())
        assert best-e == next_weight-e
    assert last_missing == max(table.values())-b[1]
    assert missing == sum(w//b[1] for w in table.values())
    print(f"s={s}, r={r}, feasible counts={total+1}, "
          f"missing={missing}, last missing={last_missing}")
    return total+1


def query(s, r, e, minimum):
    b, g, q, s_min = parameters(r)
    if s < s_min:
        raise ValueError(f"The sufficient condition (1) requires s >= {s_min}")
    total = dot(b, caps(s, r))
    if not 0 <= e <= total:
        raise ValueError(f"Count e must lie in [0,{total}]")
    digits, threshold = decode(s, b, g, q, e)
    last = dot(b, polynomial(s, [d-1 for d in q]))-b[1]
    print(f"s={s}, r={r}, e={e}, E*={total}, modulus={b[1]}")
    print("digits z_2,...,z_r =", digits[2:])
    print("threshold =", threshold, "last missing =", last)
    print("zero deficit possible =", e >= threshold)
    if minimum:
        for delta in range(min(b[1], total-e+1)):
            if decode(s, b, g, q, e+delta)[1] <= e+delta:
                print("minimum deficit =", delta)
                return
        raise AssertionError("The feasible endpoint or next multiple must work")


def main():
    if len(sys.argv) > 1:
        if len(sys.argv) == 4 or (len(sys.argv) == 5 and sys.argv[4] == "--minimum"):
            query(*map(int, sys.argv[1:4]), len(sys.argv) == 5)
            return
        raise SystemExit("Usage: python -B check_residue.py [s r e [--minimum]]")
    if not __debug__:
        raise RuntimeError("Self-tests require assertions. Remove -O or -OO.")
    small = {(s,2) for s in range(4,9)} | {(7,3), (8,3)}
    cases = small | {(parameters(r)[-1]+d, r)
                     for r in range(2,8) for d in (0, 1, 6)}
    representatives = checked = 0
    for s, r in sorted(cases):
        table = check_representatives(s, r)
        representatives += len(table)
        if (s, r) in small:
            checked += check_spectrum(s, r, table)
    print("polynomial and shadow parameter pairs", len(cases))
    print("representative, increment and decoding checks by digit vector", representatives)
    print("full spectrum parameter pairs", len(small))
    print("zero-deficit and minimum deficit values checked", checked)
    print("PASS")


if __name__ == "__main__":
    main()
