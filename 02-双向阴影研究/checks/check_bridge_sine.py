"""Coefficient check for the two one-step arcsine estimates."""
from collections import defaultdict
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
def const(n):
    if isinstance(n,Poly): return n
    return Poly({0:n})
class Poly(dict):
    """Exact sparse polynomials. A key is 4096*i + 64*j + k.
    Every intermediate has total degree <= 33, so multiplication
    cannot carry from an exponent to the next."""

    def __add__(self,other):
        r=Poly(self)
        for i,c in const(other).items():r[i]=r.get(i,0)+c
        return Poly((i,x)for i,x in r.items() if x)
    __radd__=__add__
    def __neg__(self):return Poly((i,-c) for i,c in self.items())
    def __sub__(self,other):return self+-const(other)
    def __rsub__(self,other):return -self+other
    def __mul__(self,other):
        h=defaultdict(int)
        for i,x in self.items():
            for j,y in const(other).items():
                h[i+j]+=x*y
        return Poly((i,x)for i,x in h.items() if x)
    __rmul__=__mul__
    def __pow__(self,k):
        m=const(1)
        for j in range(k):m*=self
        return m
def U(n,up):
    k=28 if up else 32
    return k*n*(4*n-1)+4,4*k*n
def W(n,up):
    j=1 if up else 2
    return 2*(4*n+1)*(4*n+j)+1,8*(4*n+j)
def idx(t):
    return (t//4096,(t//64)%64,t%64)
def cert(low):
    a,b,d=[Poly({k:1})+1 for k in [4096,64,1]]
    m=a+b+d-1
    u,v=((39,100) if low else (13,25))
    h=(b+d)*v-u
    j=(a+d)*v-u
    A1,B1=U(a,low)
    A2,B2=U(b,low)
    C1,D1=W(m,not low)
    C2,D2=W(d,low)
    A=A1*A2*v*v
    B=B1*B2*h*j
    C=C1*D2
    D=(b+d)**2*(2*a-1)**2*D1*C2*B1*B2*v*v
    if low:
        t=16*h*h+12*h*v-v*v
        w=8*h*v
    else:
        t=4*h+3*v
        w=2*v
    P=2*(a-1)*(t-w)
    Q=(2*a-1)*t
    p=12*(B*Q-P*A)*C*Q*D-12*(Q-P)**2*D**2-(4*B*Q-P*A)*A*C**2*Q
    if not low:
        p=-15*p*D-8*B*C**3*Q**2*A**2
    return p,A,B,C,D,P,Q

def run():
    n=Poly({4096:1})+1
    for upper in (True,False):
        for fn,top,bot in [(U,(2*n+1)**2,4*n*n),(W,4*(n+1)**2,(2*n+1)**2)]:
            a,b=fn(n,upper)
            c,d=fn(n+1,upper)
            diff=(a*d*top-b*c*bot)*(1 if upper else -1)
            assert min(diff.values())>=0
    gap=(32*n*(4*n-1)+4)*(100*n-52)*100-128*n*(100*n-39)**2
    assert min(gap.values())>0 and gap[0]>0
    for low,expected in [(True,[20,113,517,1247]),(False,[20,113,424,2555])]:
        p,A,B,C,D,P,Q=cert(low)
        for test,count in zip([B-A,D-A*C,2*(B*Q-P*A)*D-A*B*C*Q,p],expected):
            assert len(test)==count and test[0]>0
            assert all(k>=0 and sum(idx(k))<=33 and c>0 for k,c in test.items())
            print('L' if low else 'H','positive terms',len(test),'degree',max(sum(idx(k)) for k in test))
    print('PASS. Rational bounds and all eight coefficient checks.')

if __name__=='__main__':
    run()
