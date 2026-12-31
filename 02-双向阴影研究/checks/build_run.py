"""Search certificates for the explicit run-endpoint flow using SciPy."""

import gzip
import json
from math import comb
import sys
from time import monotonic
from build_linear import np,linprog,hstack,generators,forced,tests,exact_terms
from check_linear import target
from check_run import rule,file_for,verify


def proofs(m,D,edges):
    pairs,M=generators(m)
    positions=np.array([s for s in range(1,1<<m) if s.bit_count()>=2])
    M=M[positions]
    left,right=np.array(pairs).T
    rev=[int(format(s,f"0{m}b")[::-1],2) for s in range(1<<m)]
    records={}
    worst=1.
    for k,h in tests(m):
        if k<h:
            continue
        F=forced(m,k,h)
        active=np.flatnonzero(((left&F)==0)|((right&F)==0)|(((left|right)&F)==F))
        A=M[:,active]
        A=hstack((A,(A@np.ones(A.shape[1]))[:,None]),format="csr")
        cost=np.zeros(A.shape[1])
        cost[-1]=-1
        residual=target(m,k,h,D,edges)
        rhs=np.array(residual,float)[positions]/(D*comb(2*m,m-k+h))*1e5
        sol=linprog(cost,A_eq=A,b_eq=rhs,bounds=(0,None),method="highs-ipm",
                    options={"threads":1,"time_limit":60.})
        if not sol.success or sol.fun>=0:
            raise ArithmeticError(f"No positive decomposition found at ({m},{k},{h}): {sol.message}")
        worst=min(worst,-sol.fun*1e-5)
        values=(sol.x[:-1]+sol.x[-1])*1e-5
        opts=[pairs[i] for i in active]
        records[k,h]=exact_terms(m,D,edges,k,h,values,opts)
        if k!=h:
            alt=[tuple(sorted((rev[a],rev[b]))) for a,b in opts]
            records[h,k]=exact_terms(m,D,edges,h,k,values,alt)
    print(f"Minimum residual coefficient {worst:.6g}",flush=True)
    return [(k,h,records[k,h]) for k,h in tests(m)]


def build(m):
    start=monotonic()
    base,edges=rule(m)
    scale=max(1,(10**10+base-1)//base)
    D=base*scale
    edges=[(s,i,v*scale) for s,i,v in edges]
    records=proofs(m,D,edges)
    data=json.dumps((D,edges,records),separators=(",",":")).encode("ascii")
    file_for(m).write_bytes(gzip.compress(data,compresslevel=9,mtime=0))
    verify(m)
    print(f"Elapsed time {monotonic()-start:.1f} seconds",flush=True)


if __name__=="__main__":
    for m in sys.argv[1:]:
        build(int(m))
