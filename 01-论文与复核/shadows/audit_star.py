"""Diagnostics for star-scratch.md.

The finite identity is checked with integers. The asymptotic estimates
are tested independently via hypergeometric tails in Decimal. These last
values are numerical checks, not the proof of any asymptotic assertion.
"""
from decimal import Decimal as D, getcontext, ROUND_HALF_EVEN
from functools import lru_cache
from math import comb

getcontext().prec=55
pi=D('3.1415926535897932384626433832795028841971693993751058209749445923')
one=D(1)
def nearest(z):
    return int(z.to_integral_value(rounding=ROUND_HALF_EVEN))

def f(x):
    term=one
    s=one
    for i in range(1,101):
        term=term*(-x)/i
        s+=term/(2*i+1)
        if abs(term)<D('1e-55'):
            break
    return (pi*x).sqrt()-2*x*s

def centre():
    a,b=D('0.1'),D('0.5')
    for _ in range(180):
        x=(a+b)/2
        if f(x)>2*x*(-x).exp():
            a=x
        else:
            b=x
    return x,f(x)
x0,C=centre()
u=(pi*x0).sqrt()/2
b=(1-2*x0)/(2*x0)

def lambert(z):
    w=z.ln()
    for i in range(24):
        d=w.exp()
        w-=(w*d-z)/(d*(1+w))
    return w

def constants(T):
    A=D(1)/8+D(T*(T+3))/4
    B=(T-2*A)*b+A/(3*x0)+T*T/(4*(1-x0))-T*T*b*b/2
    return A,B

def threshold(T,k):
    A,B=constants(T)
    H=lambert(C*k/T)
    value=k*k/H-k*(u+T*H*b)/(H*(H+1))+H*(H/6-B)/(H+1)
    return H,value

def prediction(T,R,k,x):
    h=D(k*k)/R
    q=T*k*h.exp()/R
    A,_=constants(T)
    F,g=f(x),(-x).exp()
    L=g-F
    m0=F/q-1+(pi*x).sqrt()/(2*k)+(-h).exp()*L
    m1=m0-h*h*F/(6*R*q)
    corr=(F/4-(x+1)*g/2+(T-2*A)*L)/q+(D(1)/4+A/3)/x
    return m0,m1,m1+h*corr/R


def hyper(n,a,s,cut,upper):
    """Probability of Y>cut (upper) or Y<=cut, Y hypergeometric (n,a,s)."""
    mode=(a+1)*(s+1)//(n+2)
    low=max(0,a+s-n)
    high=min(a,s)
    tot=one
    fav=one if (mode>cut)==upper else D(0)
    for side,stop in ((1,high),(-1,low)):
        j=mode
        w=one
        while j!=stop:
            if side==1:
                p=(a-j)*(s-j)
                q=(j+1)*(n-a-s+j+1)
            else:
                p=j*(n-a-s+j)
                q=(a-j+1)*(s-j+1)
            if q<=0 or p>q:
                raise ArithmeticError((n,a,s,mode,j,p,q))
            w=w*p/q
            j+=side
            tot+=w
            if (j>cut)==upper:
                fav+=w
            if w*(n+1)<D('1e-44'):
                break
    return fav/tot

@lru_cache(None)
def ratio(T,R,k):
    z=one
    for t in range(1,k+1):
        z=z*(R-t+1)/(R+T+t)
    return z

def direct(T,R,k,j):
    n=2*R+T
    w=R-j
    a=2*w+T+1
    z=hyper(n,a,R,w,False)-D(R)/n
    z+=ratio(T,R,k)*hyper(n,a,R-k,w,True)
    x=D(k*k)*w/(R*j)
    return x,2*R*z*(pi*x).sqrt()/(T*k)

def count(n,r):
    return comb(n,r) if 0<=r<=n else 0

def score(T,R,k,j):
    n=2*R+T
    a=n-2*j+1
    def lower(s):
        return sum(comb(a,t)*count(n-a,s-t) for t in range(R-j+1))
    return lower(R)-lower(R-k)

def finite():
    checked=0
    for T in range(1,5):
        for R in range(2,41):
            n=2*R+T
            for k in range(1,R+1):
                old=score(T,R,k,1)
                for j in range(1,R):
                    nxt=score(T,R,k,j+1)
                    w=R-j
                    rhs=comb(2*w+T,w)*((T*j+T*k+2*k*w)*count(2*j,j-k)-T*j*comb(2*j,j))
                    if (nxt-old)*(2*j*(2*w+T))!=rhs:
                        raise ArithmeticError(T,R,k,j)
                    checked+=1
                    old=nxt
    print("Integer adjacent identities:",checked,flush=True)
    for T,R,k in ((1,71,8),(2,171,17),(4,184,19)):
        for j in (R//3,2*R//3,R-3):
            x,y=direct(T,R,k,j)
            base=score(T,R,k,j)-score(T,R,k,1)
            exact=D(base)*2*R*(pi*x).sqrt()/(T*k*comb(2*R+T,R))
            if abs(y-exact)>D('1e-38'):
                raise ArithmeticError((T,R,k,j,y,exact))
    print("Direct tail summation matched nine exact scores.",flush=True)

def sample(T,k):
    H,r0=threshold(T,k)
    R=nearest(r0)
    h=D(k*k)/R
    xstar=x0-T*h*x0/(k*(1-x0))
    vals=[]
    for x in map(D,("0.125","0.5","1.0")):
        j=nearest(k*k/(h+x))
        x,y=direct(T,R,k,j)
        m0,m1,m2=prediction(T,R,k,x)
        vals.append((y-m2)*R)
    j=nearest(k*k/(h+xstar))
    x,y=direct(T,R,k,j)
    approx=R-y*R/(h+1)
    print(T,k,R,"H",f"{H:.6f}","scaled errors",
          *(f"{v:.7f}" for v in vals),"R-location",f"{(approx-r0)*H:.7f}",flush=True)

if __name__=="__main__":
    print("x0, C, b",x0,C,b)
    finite()
    for T in (1,2,5):
        for k in (100,1000,10000,100000):
            sample(T,k)
