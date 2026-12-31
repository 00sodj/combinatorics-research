"""Build exact certificates. SciPy only suggests a support for each identity.

Run with explicit ranks, e.g. "python build_flat.py 6 7". The stand-alone
checker check_flat.py has no third-party dependencies.
"""

from fractions import Fraction
from math import gcd, lcm
from time import monotonic
import gzip
import json
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from check_flat import file_for, representatives, target, verify


def generators(m):
    pairs = []
    for union in range(1,1<<m):
        b = (union-1) & union
        while b:
            a = union ^ b
            if a < b:
                pairs.append((a,b))
            b = (b-1)&union
    rows = np.array([(a-1,b-1,(a|b)-1) for a,b in pairs]).ravel()
    cols = np.repeat(np.arange(len(pairs)),3)
    vals = np.tile(np.array([-1.,-1.,1.]),len(pairs))
    M=coo_matrix((vals,(rows,cols)),shape=((1<<m)-1,len(pairs))).tocsr()
    return pairs, M


def exact_solution(pairs,v):
    """Sparse integer elimination on the suggested support, then back substitution."""
    rows = [{} for _ in v]
    rhs = list(v)
    touched = [set() for _ in pairs]
    for k,(a,b) in enumerate(pairs):
        for i,s in ((a-1,-1),(b-1,-1),((a|b)-1,1)):
            rows[i][k] = s
            touched[k].add(i)
    pivots = []
    live = {i for i,r in enumerate(rows) if r}
    while live:
        i = min(live,key=lambda i: len(rows[i]))
        live.remove(i)
        row = rows[i]
        k = min(row,key=lambda j:len(touched[j]))
        pivots.append((k,row,rhs[i]))
        for j in row:
            touched[j].remove(i)
        a = row[k]
        for h in tuple(touched[k]):
            old = rows[h]
            b = old[k]
            g = gcd(a,b)
            c,d = a//g,b//g
            val = c*rhs[h]-d*rhs[i]
            rr = {j:c*z for j,z in old.items()}
            for j,z in row.items():
                vv = rr.get(j,0) - d*z
                if vv:
                    rr[j] = vv
                    touched[j].add(h)
                else:
                    del rr[j]
                    touched[j].remove(h)
            common = gcd(val,*rr.values())
            if common>1:
                val //= common
                rr = {j:z//common for j,z in rr.items()}
            rhs[h],rows[h] = val,rr
            if not rr:
                live.remove(h)
                if val:
                    return None
    x = [Fraction() for _ in pairs]
    for k,row,y in reversed(pivots):
        x[k] = (Fraction(y)-sum(x[j]*z for j,z in row.items()))/row[k]
        if x[k]<0:
            return None
    den = lcm(*(t.denominator for t in x))
    certificate = [(a,b,int(t*den)) for (a,b),t in zip(pairs,x) if t]
    check = [t*den for t in v]
    for a,b,w in certificate:
        check[(a|b)-1]-=w
        check[a-1]+=w
        check[b-1]+=w
    return None if any(check) else (den,certificate)


def solve(pairs,M,v):
    rhs = np.array(v,dtype=float)
    rhs *= 1.e6 / max(abs(rhs))
    for attempt in range(12):
        cost = np.ones(len(pairs))
        if attempt:
            cost = np.random.default_rng(attempt).random(len(pairs))
        out = linprog(cost,A_eq=M,b_eq=rhs,bounds=(0,None),method="highs-ds")
        if not out.success:
            continue
        active = [pairs[i] for i in np.flatnonzero(out.x>1.e-8)]
        answer = exact_solution(active,v)
        if answer is not None:
            return answer
    raise ArithmeticError("No exact nonnegative solution on proposed supports")


def build(m):
    start = monotonic()
    pairs,M = generators(m)
    reps = representatives(m)
    records = []
    for i,law in enumerate(reps,1):
        v = target(m,law)
        den,proof = solve(pairs,M,v)
        records.append(json.dumps((law,den,proof),separators=(",",":"))+"\n")
        if i%10==0:
            print(f"m={m}, {i}/{len(reps)}, {monotonic()-start:.1f} s",flush=True)
    data = "".join(records).encode('ascii')
    file_for(m).write_bytes(gzip.compress(data,compresslevel=9,mtime=0))
    verify(m)


if __name__ == "__main__":
    for rank in sys.argv[1:]:
        build(int(rank))
