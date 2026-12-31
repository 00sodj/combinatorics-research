"""Build common linear certificates using SciPy; verify with check_linear.py.

Run 'python build_linear.py 2 3 4 5 6 7 8'. Certificates contain only
integers. The floating point solver provides a starting point, and all
identities are repaired and checked exactly before the results are used.
"""

import os
os.environ.update(OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")

import gzip
import json
from math import comb
import sys
from time import monotonic
from warnings import filterwarnings

import numpy as np
from scipy.sparse import block_diag, coo_matrix, csr_matrix, hstack, vstack
from scipy.optimize import linprog

from check_linear import counts, file_for, target, tests, verify

filterwarnings("ignore", category=Warning, message="Unrecognized options.*")


def generators(m):
    pairs = []
    for union in range(1,1<<m):
        b = (union-1) & union
        while b:
            a = union ^ b
            if a < b:
                pairs.append((a,b))
            b = (b-1)&union
    rows = np.array([(a,b,a|b) for a,b in pairs]).ravel()
    cols = np.repeat(np.arange(len(pairs)),3)
    vals = np.tile(np.array([-1.,-1.,1.]),len(pairs))
    M = coo_matrix((vals,(rows,cols)),shape=(1<<m,len(pairs))).tocsr()
    return pairs,M


def forced(m,k,ell):
    return ((1<<k)-1) | ((1<<m)-(1<<(m-ell)))


def solve(m):
    start = monotonic()
    pairs,M = generators(m)
    positions = [s for s in range(1,1<<m) if s.bit_count()>=2]
    identifiers = {p:i for i,p in enumerate(pairs)}
    q = [(s,i) for s in positions for i in range(m) if s>>i&1]
    indices = [identifiers[tuple(sorted((s^(1<<i),1<<i)))] for s,i in q]
    M = M[positions]
    T = M[:,indices]
    selector = np.array([i for s,i in q])
    alltests = [(0,0)]+tests(m)
    H = np.array([counts(m,k,ell) for k,ell in alltests],float)
    H /= H.sum(axis=1)[:,None]
    H[0] *= 2
    stars = np.array([[s>>i&1 for i in range(m)] for s in range(1<<m)],float)
    V = H[:,positions]
    P = (H@stars)[:,selector]
    V[1:] -= V[0]
    P[1:] -= 1

    # On every generator with both parts meeting forced positions, all
    # forced positions must belong to the union. Only search this subcone.
    left,right = np.array(pairs).T
    blocks = [csr_matrix((len(positions),0))]
    options = []
    for k,ell in alltests[1:]:
        F = forced(m,k,ell)
        active = np.flatnonzero(((left&F)==0)|((right&F)==0)|(((left|right)&F)==F))
        blocks.append(M[:,active])
        options.append([pairs[i] for i in active])
    extra = block_diag(blocks,format="csr")
    flow = vstack([T.multiply(row) for row in P],format="csr")
    shift = (extra@np.ones(extra.shape[1])).reshape((-1,1))
    A = hstack([flow,extra,shift],format="csr")
    objective = np.zeros(A.shape[1])
    objective[-1] = -1.
    print(f"m={m}, {A.shape} constraints and variables, {A.nnz} entries",flush=True)
    output = linprog(objective,A_eq=A,b_eq=V.ravel()*1e5,method="highs-ipm",
                     bounds=(0,None),options={"threads":1,"time_limit":480.})
    if not output.success:
        raise ArithmeticError(output.message)
    solution = output.x/1e5
    print(f"Minimum residual coefficient {solution[-1]:.6g}, "
          f"search took {monotonic()-start:.1f} seconds",flush=True)
    return dict(zip(q,solution[:len(q)])),solution[len(q):-1]+solution[-1],options


def rationalize_flow(m,D,weights):
    base = counts(m,0,0)
    source = [2*b*D//sum(base) for b in base]
    edges = []
    for s in reversed(range(1,1<<m)):
        idx = [i for i in range(m) if s>>i&1]
        values = [max(0,round(float(weights.get((s,i),0))*D)) for i in idx]
        values[values.index(max(values))] += source[s]-sum(values)
        for i,y in zip(idx,values):
            if y<0:
                raise ArithmeticError("Rounding the flow produced a negative edge")
            if y:
                edges.append((s,i,y))
                source[s^(1<<i)] += y
    return edges


def exact_terms(m,D,edges,k,ell,weights,options):
    residual = target(m,k,ell,D,edges)
    scale = D*comb(2*m,m-k+ell)
    terms = {}

    def insert(a,b,value):
        key = tuple(sorted((a,b)))
        terms[key] = terms.get(key,0)+value
        residual[a|b] -= value
        residual[a] += value
        residual[b] += value

    for (a,b),q in zip(options,weights):
        insert(a,b,round(float(q)*scale))

    # Eliminate the residual in descending inclusion order, keeping only
    # subsets of the forced positions. Their equations pair by complement.
    F = forced(m,k,ell)
    for s in reversed(range(1,1<<m)):
        unforced = s & ~F
        if not unforced or s.bit_count()<2 or not residual[s]:
            continue
        a = unforced & -unforced
        insert(a,s^a,residual[s])
    for a in range(1,F):
        b = F^a
        if a&F==a and a<b and residual[a]:
            insert(a,b,-residual[a])
    if any(residual[1:]) or min(terms.values())<0:
        raise ArithmeticError(f"Exact repair failed at {(m,k,ell)}")
    return [(a,b,v) for (a,b),v in terms.items() if v]


def build(m):
    flow,weights,options = solve(m)
    D = comb(2*m,m)*10**10
    edges = rationalize_flow(m,D,flow)
    records = []
    offset = 0
    for (k,ell),allowed in zip(tests(m),options):
        span = weights[offset:offset+len(allowed)]
        proof = exact_terms(m,D,edges,k,ell,span,allowed)
        records.append((k,ell,proof))
        offset += len(allowed)
    data = json.dumps((D,edges,records),separators=(",",":")).encode("ascii")
    file_for(m).write_bytes(gzip.compress(data,compresslevel=9,mtime=0))
    verify(m)


if __name__ == "__main__":
    for rank in sys.argv[1:]:
        build(int(rank))
