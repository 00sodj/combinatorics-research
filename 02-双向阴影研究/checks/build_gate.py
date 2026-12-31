"""Optional floating point search for the integer gate certificate.

Run with NumPy and SciPy. The verifier uses neither library.
The search output may vary with the LP solver version. Always check it
using check_gate.py, which verifies the inequalities using integers only.
"""
import os
for tag in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[tag]='1'
import json,gzip
from pathlib import Path
from math import comb
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
import scipy.sparse as sp
import time
def tests(pc,mc):
    return [(0,k) for k in range(1,pc+1)]+[(k,0) for k in range(1,pc+1)]+[(k,l) for k in range(1,mc+1) for l in range(1,mc+1)]
@lru_cache(None)
def tri(n):
    return np.array([comb(n,i) for i in range(n+1)],float)
@lru_cache(30000)
def den(m,k,l):
    up=m-k+l
    return comb(2*m,up)
@lru_cache(30000)
def q(m,k,l,T):
    # no positive in T
    if T and (k>=T[0] or l>m-T[-1]):return 0.
    w=np.array([1.])
    prev=0
    for j in T:
        t=2*j-1
        w=np.convolve(w,tri(t-prev))
        w[j-k:]=0
        prev=t
    w=np.convolve(w,tri(2*m-prev))
    return w[m-k+l]/den(m,k,l)
def flip(m,T):
    return tuple(m+1-x for x in reversed(T))
def intervals(m,n,shape='all',extra=None):
    F=[tuple(range(1,i+1)) for i in range(n+1)]
    G=[]
    for i in range(n+1):
        for j in range(i+1):
            if not i:continue
            if shape=='rim' and i<n and j>0:continue
            if shape=='base' and i<n and j>3:continue
            G.append(F[i]+flip(m,F[j]))
    if extra is not None:
        for i,j in extra:
            G.append(tuple(sorted(i+flip(m,j))))
    return G
def solve(m,G,D,details=False,limit=30,method='highs-ipm',quiet=False):
    start=time.perf_counter()
    nodes=sorted(set(min(T,flip(m,T)) for T in G),key=lambda a:(len(a),a))
    ns=len(nodes)
    ids={T:i for i,T in enumerate(nodes)}
    units=[np.arange(m),np.arange(m)[::-1]]
    def cols(T):
        R=flip(m,T)
        return ids[min(T,R)]*m+units[T>R]
    edges=[]
    rhs=[]
    op=np.array([[1-q(m,k,l,(j,)) for j in range(1,m+1)] for k,l in D])
    for T in nodes:
        for i,u in enumerate(T):
            U=T[:i]+T[i+1:]
            R=flip(m,U)
            if min(U,R) not in ids:continue
            if T==flip(m,T) and U>R:continue
            rhs.extend(op[z,u-1]-q(m,k,l,U)+q(m,k,l,T) for z,(k,l) in enumerate(D))
            edges.append((T,U))
    ne=len(edges)
    E=np.array([cols(T) for T,U in edges]).ravel()
    F=np.array([cols(U) for T,U in edges]).ravel()
    delta=sp.coo_matrix((np.r_[np.ones(len(E)),-np.ones(len(E))],(np.tile(np.arange(ne*m),2),np.r_[E,F])),shape=(ne*m,ns*m)).tocsr()
    P=sp.kron(sp.eye(ne),sp.csr_matrix(op),format='csr')@delta
    Aub=sp.vstack([P,-delta],format='csr')
    Aub=sp.hstack([Aub,np.r_[-np.ones(len(rhs)),np.zeros(ne*m)][:,None]],format='csr')
    bub=np.r_[rhs,np.zeros(ne*m)]
    H=sp.kron(sp.eye(ns),np.ones((1,m)),format='csr')
    beq=[max(0,len(T)-2+2*q(m,0,0,T)) for T in nodes]
    extra=[]
    for T in nodes:
        if T==flip(m,T):
            row=cols(T)
            extra.extend(zip(row[:m//2],row[::-1][:m//2]))
    u,v=np.array(extra).T
    Hex=sp.coo_matrix((np.r_[np.ones(len(u)),-np.ones(len(u))],(np.tile(np.arange(len(u)),2),np.r_[u,v])),shape=(len(u),ns*m))
    H=sp.vstack([H,Hex],format='csr')
    H=sp.hstack([H,sp.csr_matrix((H.shape[0],1))],format='csr')
    beq=np.r_[beq,np.zeros(len(u))]
    obj=np.r_[np.zeros(ns*m),1.]
    sol=linprog(obj,Aub,bub,H,beq,bounds=[(0,None)]*(ns*m)+[(None,None)],method=method,options={'time_limit':limit, 'dual_feasibility_tolerance':1e-10, 'primal_feasibility_tolerance':1e-10, 'ipm_optimality_tolerance':1e-11})
    if not sol.success:print(sol.message,flush=True);return
    if not quiet:print(m,ns,ne,len(D),sol.fun,'time',round(time.perf_counter()-start,2),flush=True)
    B=-sol.ineqlin.marginals[:len(rhs)].reshape(ne,-1)
    Y=-sol.ineqlin.marginals[len(rhs):].reshape(ne,-1)
    if details:
        for vals,(T,U) in zip(B,edges):
            if max(vals)>1e-6:print(U,'+',set(T)-set(U),[(i,round(float(v),6)) for i,v in zip(D,vals) if v>1e-6])
    return sol.fun,edges,B,Y

SCALE=10**12
def build(m):
    if m==24: n,pc,mc,shape=12,7,4,'all'
    elif m==25: n,pc,mc,shape=9,4,3,'all'
    elif m<=27: n,pc,mc,shape=8,4,2,'all'
    elif m<=30: n,pc,mc,shape=8,4,3,'rim'
    elif m==31: n,pc,mc,shape=13,5,0,'all'
    elif m==32: n,pc,mc,shape=10,4,0,'all'
    elif m<=33: n,pc,mc,shape=11,5,0,'rim'
    elif m<=37: n,pc,mc,shape=8,5,0,'rim'
    elif m<=44: n,pc,mc,shape=7,5,0,'rim'
    elif m<=53: n,pc,mc,shape=5,6,0,'rim'
    else: n,pc,mc,shape=4,6,0,'rim'
    G=intervals(m,n,shape)
    if m>=45:
        last=8 if m>=48 else 7
        G=[tuple(last if j==n else m+1-last if j==m+1-n else j for j in T) for T in G]
    D=tests(pc,mc)
    val,edges,Z,Y=solve(m,G,D,method='highs-ipm',quiet=True)
    if val<1/5000: raise ValueError(('insufficient margin',m,val))
    out=[]
    count=0
    for (T,U),z,y in zip(edges,Z,Y):
        active=[[k,l,round(float(a)*SCALE)] for (k,l),a in zip(D,z) if a>0.5/SCALE]
        nz=[[j,round(float(b)*SCALE)] for j,b in enumerate(y,1) if b>0.5/SCALE]
        if active or nz:out.append([U,next(iter(set(T)-set(U))),active,nz])
        count+=len(active)
    print(m,round(val,8),len(out),count,flush=True)
    return out
def generate(ranks):
    data=[[m,build(m)] for m in ranks]
    enc=json.dumps(data,separators=(',',':')).encode()
    Path('gate-duals.json.gz').write_bytes(gzip.compress(enc,compresslevel=9,mtime=0))
    print('raw',len(enc),'compressed',os.path.getsize('gate-duals.json.gz'))
if __name__=='__main__':
    generate(range(24,89))
