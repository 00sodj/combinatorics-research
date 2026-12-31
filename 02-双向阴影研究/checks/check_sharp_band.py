"""Exact checks for The sharp linear threshold for one comparison position."""
from fractions import Fraction as F
from math import comb, prod
if not __debug__:
    raise SystemExit('Remove -O.')

A=F(193,1000)
Z=1-A*A
LOW=F(19315736059858,10**14)
HIGH=LOW+F(1,10**14)
START=2048
T=50

def b(t):
    return F(comb(2*t,t),4**t)

def H(t,a):
    return sum(S(t,j)*((1-a)/2)**(t+j-1)*((1+a)/2)**(t-j)
               for j in range(1,t+1))

def rho(t):
    return (1-A)*Z**(t-1)

def S(t,j):
    value,rem=divmod(j*comb(2*t,t-j),t)
    assert rem==0
    return value

def falling(n,k):
    return prod(range(n-k+1,n+1))

def D(t,m):
    return sum(S(t,j)*S(t,h)*falling(m,2*t+j+h-2)*falling(m,2*t-j-h)
               for j in range(1,t+1) for h in range(1,t+1))

def N(t,m,k):
    return sum(S(t,j)*falling(m-k,t+j-1)*falling(m+k,t-j)
               for j in range(1,t+1))

def add(p,q,w):
    assert len(p)==len(q)
    for i,v in enumerate(q):
        p[i]+=w*v

def linear_factors(factors):
    p=[1]
    for a,b in factors:
        q=[0]*(len(p)+1)
        for i,v in enumerate(p):
            q[i]+=a*v
            q[i+1]+=b*v
        p=q
    return p

def gap_poly(t,a,d=0):
    # Numerator H_t(m,am+d) - 2M_tt after clearing
    # (2m)_(4t-2) and a common denominator, in x=m-2048.
    d=F(d)
    r=a.denominator*d.denominator
    ka=int(r*a)
    kd=int(r*d)
    assert ka==r*a and kd==r*d
    n=2*t-1
    coeff=[0]*(2*n+1)
    m0=START
    for j in range(1,t+1):
        left=[((r-ka)*m0-kd-r*i,r-ka) for i in range(t+j-1)]
        right=[((r+ka)*m0+kd-r*i,r+ka) for i in range(t-j)]
        tail=[(2*m0-i,2) for i in range(n,2*n)]
        add(coeff,linear_factors(left+right+tail),S(t,j))
        for h in range(1,t+1):
            u=2*t+j+h-2
            factors=[(m0-i,1) for i in range(u)]+[(m0-i,1) for i in range(2*n-u)]
            add(coeff,linear_factors(factors),-2*S(t,j)*S(t,h)*r**n)
    return coeff

def constants():
    g=1-F(4*T,START-2*T+2)
    C=1/(1-F(T-1,START))
    assert g==F(35,39)
    assert C*(1-A)<=g
    assert all((C*rho(t))**2 <= 16*b(t)**2*g**3 for t in range(1,T+1))
    assert Z**(T-1)<=2*b(T)
    assert Z*F(2*T+2,2*T+1)<1
    beta=(1-A)/(1+A)
    assert 3*beta<=5*beta**2< F(23,10) and 7*beta<5
    assert F(23,10)*rho(13)<=1+A
    assert F(23,10)*793*Z**397<1 and 795*Z<793
    assert ((1-A)*START+11)/((1+A)*START-10)<F(7,10)
    for t in range(1,13):
        for l in range(t):
            u=prod(F(t-j,t+j) for j in range(1,l+1))
            assert rho(t)*(2*l+1)*F(7,10)**l*u<=1+A
    print('fixed constants and 78 short terminal-run bounds: PASS')

def blocks():
    for t in range(1,T+1):
        if t in {4,5,6}:
            p=gap_poly(t,A)
            assert min(p)>0 if t==5 else max(p)<0
        else:
            q=(1-F(t-1,START))*(1-F(4*t,START-2*t+2))
            assert H(t,A)<2*b(t)**2*q
    assert min(gap_poly(5,LOW,F(922,1000)))>0
    assert max(gap_poly(5,HIGH,F(925,1000)))<0
    print('50 dense blocks, including five polynomial sign tests: PASS')

def critical(m):
    base=2*D(5,m)
    scale=falling(2*m-9,9)
    def gap(k):
        return N(5,m,k)*scale-base
    low=(193*m)//1000
    high=(194*m)//1000+4
    assert gap(low)>0 and gap(high)<0
    while high-low>1:
        j=(low+high)//2
        if gap(j)>0:
            low=j
        else:
            high=j
    assert LOW*m+F(922,1000)<high<=HIGH*m+F(1925,1000)
    return high,gap(low)

def middle():
    B=F(963,1000)
    assert 1-(A-F(1,START))**2 < B
    assert B**(START//2)<F(1,10**10)
    assert B*F(10002,10000)**18<1
    for m in (10000,10001):
        assert B**(m//2)*(2*m)**18<1
    for m in range(START,10000):
        k,gap=critical(m)
        assert gap*10**10>falling(2*m,18)
    print('strictness at the central position: 7952 ranks and the infinite tail: PASS')
    for m in (2048,4096,8192,10000,100000,1000000):
        print('m',m,'threshold',critical(m)[0])

def asymptotic():
    t=5
    assert H(t,LOW)>2*b(t)**2>H(t,HIGH)
    # Bound the derivative and correction by natural interval arithmetic.
    def choose2(i):
        return i*(i-1)//2
    dlo=dhi=hlo=hhi=F(0)
    for j in range(1,6):
        u,v=4+j,5-j
        p=S(t,j)*((1-HIGH)/2)**u*((1+LOW)/2)**v
        q=S(t,j)*((1-LOW)/2)**u*((1+HIGH)/2)**v
        c=v/(1+HIGH)-u/(1-HIGH)
        d=v/(1+LOW)-u/(1-LOW)
        dlo+=min(p*c,q*c)
        dhi+=max(p*d,q*d)
        c=18-choose2(u)/(1-HIGH)-choose2(v)/(1+LOW)
        d=18-choose2(u)/(1-LOW)-choose2(v)/(1+HIGH)
        hlo+=min(p*c,q*c)
        hhi+=max(p*d,q*d)
    D1=F(0)
    for j in range(1,6):
        for r in range(1,6):
            u=8+j+r
            D1+=F(S(t,j)*S(t,r),2**18)*(F(153,2)-choose2(u)-choose2(18-u))
    assert D1==F(-52621,131072) and dhi<0
    vals=[(2*D1-h)/d for h in (hlo,hhi) for d in (dlo,dhi)]
    assert F(92286508968,10**11)<min(vals)<=max(vals)<F(92286508970,10**11)
    print('root and constant term enclosures: PASS')

if __name__=='__main__':
    constants()
    blocks()
    middle()
    asymptotic()
    print('PASS: sharp threshold for one position at either axis.')
