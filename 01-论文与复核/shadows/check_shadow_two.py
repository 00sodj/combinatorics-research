"""Finite arithmetic for the two-step shadow paper, using integer polynomials and fractions.
Run with Python 3.10+ without -O. No external modules.
"""
from collections import defaultdict
from math import comb
from fractions import Fraction as F

class P(dict):
    def __init__(self,d):
        if isinstance(d,dict):super().__init__((k,v) for k,v in d.items() if v)
        else:super().__init__({(0,0):d} if d else {})
    def __neg__(self): return P({k:-v for k,v in self.items()})
    def __add__(self,o):
        z=defaultdict(int,self)
        for k,v in P(o).items():z[k]+=v
        return P(z)
    __radd__=__add__
    def __sub__(self,o):return self+(-P(o))
    def __rsub__(self,o):return (-self)+o
    def __mul__(self,o):
        z=defaultdict(int)
        for (a,b),u in self.items():
            for (c,d),v in P(o).items():z[a+c,b+d]+=u*v
        return P(z)
    __rmul__=__mul__

def cert(A,B,W):
    # T=A/W, r=B/W. Keep numerators N_h,D_h under the same W^(2h) scaling.
    n,d=0,1
    for h,(u,v) in enumerate([(1,1),(2,3),(5,9),(14,28),(42,90)]):
        i=B-h*W; M=2*i+A
        S=(u*A-(v-u)*i)*d+M*n
        if h==1: n1,d1=n,d
        if h==2: n2,d2=n,d
        if h==3: n3,d3=n,d
        if h==4: n4,d4=n,d; S4=S
        n,d=(M-W)*S,i*(i+A)*d
    i=B-W
    lden,lnum=i,i+A-W
    rden,rnum=i+A,i-W
    U=2*d1+n1; V=3*d1; V0=V-n1; C=V0*rden-n1*rnum
    Dp,Np=9*d2-n2,5*d2+n2
    # kappa*ell >= lambda*rho
    K=C*lnum-V*lden*rnum
    # H=ell+1-(v-z)*rho/U - lambda*rho/kappa - psi*(v-z)/(U*(ell+1))
    # multiply by lden * U * rden * C * Dp * (lden+lnum)
    H=((lnum+lden)*U*rden-V0*rnum*lden)*C*Dp*(lden+lnum)
    H-=V*rnum*lden*U*rden*Dp*(lden+lnum)
    H-=Np*V0*lden*lden*rden*C
    return dict(K=K,H=H,J=Dp*V-Np*U,L=13*d3-3*n2*(B-2*W)*(B-2*W+A)-n3,
                R=7*d3-n3,S=24*d4-n4,T=-S4)

x=P({(1,0):1}); y=P({(0,1):1})

def certificate():
    T=x+2
    for k in ('J','L','R','S','T','K','H'):
        low=15
        T=x+low
        if k in ('H','K'):
            W=5*(1+y)
            f=cert(W*T, T*(13+18*y), W)[k]
        else:
            f=cert(5*T,13*T+5*y,5)[k]
        assert f[0,0]>0 and min(f.values())>0
        print(k, 'lower T',low, 'terms',len(f),'least coefficient',min(f.values()))


def test(T,r,verbose=False):
    z=F(0)
    mode=[]
    for h in range(r):
        i=r-h
        M=2*i+T
        u=comb(2*h+1,h)-comb(2*h+1,h+2)
        v=comb(2*h+1,h)-comb(2*h+1,h+3)
        sig=u*T-(v-u)*i+M*z
        if sig<=0 or i==1:
            mode.append('stop')
            break
        nextz=sig*(M-1)/i/(i+T)
        if 2*z <=v-u:
            mode.append('D')
        else:
            xi=z if h==1 else 0
            rho=F(i-1,i+T)
            ell=F(i+T-1,i)
            U=u+z
            theta=(u+v)/U
            lam=(v-z+xi)/U
            kappa=(v-z-rho*xi)/U
            beta=ell-(v-z)/U
            gamma=1-rho*(v-z)/U
            alpha=nextz/U
            eta=1+F(2*(h+1),h+4)
            G=eta*theta-alpha
            psi=(theta+alpha)/G
            assert 0<kappa<=1 and kappa*ell>=lam*rho and G>=1
            eps=max(0,1-lam/psi)
            assert eps<=F(T,i*(i+T-1)) and eta*theta*(1-eps)>=G
            adj=beta-eps*(i+T-1)
            assert 0<=adj<=ell
            margin=ell+gamma-lam*rho/kappa-psi*(ell-adj)/(ell+1)
            assert margin>=0
            tag='A' if xi else 'B'
            if eps:
                tag+='*'
                assert (T,r) in ((5,13),(10,26))
                print('refined case', T,r,'eps',eps,'adjusted beta',adj,'margin',margin)
            mode.append(tag)
        z=nextz
    if verbose:
        print(T,r,mode)
    return ''.join(mode)

def finite():
    count=0
    for T in range(2,15):
        paths=[test(T,r) for r in range((13*T+4)//5,4*T)]
        count+=len(paths)
        print(f'T={T}: {len(paths)} cases, longest path {max(paths,key=len)}')
    print(f'All {count} small cases passed.')

def families(i,T):
    m=2*i+T+1
    # Choose membership of subsets by increasing rank, and at fixed rank, largest mask first.
    # The resulting prerequisite order enforces right shifting and downward closure.
    order=sorted(range(1<<m),key=lambda x:(x.bit_count(),-x))
    order=[x for x in order if x.bit_count()<=2*i]
    keep=[]
    for x in order:
        need=0
        for bit in range(m):
            if x>>bit&1:
                y=x^(1<<bit)
                need |= 1<<y
                for b in range(bit+1,m):
                    if not x>>b&1: need|=1<<(y|(1<<b))
        bad=sum(1<<y for y in order if (x|y).bit_count()>2*i)
        force=(x>>m-1 and x.bit_count()!=i+1)
        keep.append((x,need,bad,force))
    def rec(j,f):
        while j<len(keep):
            x,need,bad,force=keep[j]
            j+=1
            yes=(f&need==need and not f&bad)
            if force and (f>>(x^(1<<m-1))&1):
                if not yes:return
                f|=1<<x
            elif yes:
                yield from rec(j,f|(1<<x))
        yield f
    for f in rec(0,0):
        M=1<<(m-1)
        b=f>>M
        D=f ^ (b<<M) ^ b
        if all(not D>>x&1 or x.bit_count()==i for x in range(M)):
            yield {x for x in range(1<<m) if f>>x&1}


def check_family(i,T,f):
    m=2*i+T+1
    top,p,q = (1<<(m-j) for j in range(1,4))
    R = [1<<j for j in range(m-3)]
    H = {x^top for x in f if x&top}
    D = {x for x in f if x<top} - H
    P = {x^p for x in D if x&p}
    L = {x for x in H if x<p and (x|p in H or x.bit_count()>=i)} | P
    piv = {x for x in L if x<q and x.bit_count()==i-1 and (x|q) not in L}
    B = {x for x in D if x&p and not x&q}
    C = {x for x in D if x&q and not x&p}
    B0 = {x for x in B if x^p^q not in C}
    C0 = {x for x in C if x^p^q not in B}
    E = {x for x in D if x<q}
    A = D-B-C-E
    assert len(piv)>=len(B)+len(C0)==len(C)+len(B0)
    if i>=3:
        p2,q2=q>>1,q>>2
        old={x^p for x in B}
        paid={(x,u) for x in old if x&p2 and x&q2 for u in R
              if not x&u and (x|u) in D}
        dest={x for x in old if x&q2 and not x&p2}
        assert all(x^p2^u in dest for x,u in paid)
        assert len(paid)<=(i-2)*len(dest)
        assert old<=piv
    assert all((x|y).bit_count()<=2*i-2 for x in L for y in L)
    assert all(not(x!=y and x&y==x) for x in P for y in L)
    assert all((x|y).bit_count()<=2*i-2 for x in D if not x&p for y in L-P)
    for x in L:
        for y in R+[q]:
            if x&y:
                assert x^y in L
                assert all(x^y^z in L for z in R+[q] if y<z and not x&z)
    d={x:{y for y in R if x&y and x^y^p not in D} for x in E|C}
    g={x:{y for y in R if not x&y and x^y^p not in D} for x in A|B}
    assert all(len(g[x])==i+T-1 for x in B0)
    assert sum(len(d[x]) for x in E)-sum(len(g[x]) for x in B)==i*len(E)-(i+T-1)*len(B)
    assert sum(len(d[x]) for x in C)-sum(len(g[x]) for x in A)==(i-1)*len(C)-(i+T)*len(A)
    for x in d:
        if d[x]:
            for y in D:
                if not x&y:
                    assert y&p and len(g[y])>=len(d[x])+(T if (x|y)&q else 0)
    X = {x for x in E if d[x]}|C0
    assert all((x&y).bit_count()>=2 for x in X for y in X)
    for x in X:
        assert all(y in A|B0 for y in D if not y&x)
        if x in E and any(not y&x for y in B0):
            assert all(x^u^q in C0 for u in d[x])
        assert all(x^j in L for j in R+[q] if x&j)
    return len(X)

if __name__=='__main__':
    certificate()
    finite()
    for i,T in [(2,1),(2,2),(2,3),(3,1)]:
        n=nonempty=0
        for f in families(i,T):
            n+=1
            nonempty+=(check_family(i,T,f)>0)
        print(f'i={i} T={T}: checked {n} shifted downsets, including {nonempty} with nonempty X')



