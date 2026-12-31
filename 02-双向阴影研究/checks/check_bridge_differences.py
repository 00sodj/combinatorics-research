"""Independent finite-difference check of the lattice bridge sine lemma.

Evaluate the four denominator-cleared polynomials directly as integers.
Their degrees are bounded by 33 (also in each input). A product of
binomial polynomials with nonnegative coefficient is nonnegative on
all nonnegative integer triples. No algebra or LP packages are used.
"""
from math import comb
import sys
if not __debug__:
    raise SystemExit('Enable assertions.')

def values(a,b,d,low):
    u,v,k,x,y=(39,100,28,2,1) if low else (13,25,32,1,2)
    m=a+b+d-1
    j=(a+d)*v-u
    h=(b+d)*v-u
    A=v*v*(4+k*a*(4*a-1))*(4+k*b*(4*b-1))
    B=16*k*k*a*b*h*j
    C=8*(4*d+y)*(1+2*(4*m+1)*(4*m+x))
    D=8*(4*m+x)*(1+2*(4*d+1)*(4*d+y))*16*k*k*a*b*(v*(2*a-1)*(b+d))**2
    if low:
        Q=(2*a-1)*(16*h*h+12*h*v-v*v)
        P=(2*a-2)*(16*h*h+4*h*v-v*v)
    else:
        Q=(2*a-1)*(4*h+3*v)
        P=(2*a-2)*(4*h+v)
    # Substitute the fractions into the four inequalities using
    # exact division by their known denominators.
    def ratio(mul,num,den):
        q,r=divmod(mul*num,den)
        assert r==0
        return q
    t=B*Q*D
    signcheck=2*t-ratio(2*t,P*A,Q*B)-ratio(t,A*C,D)
    f=12*B*C*Q*Q*D
    L=(f-ratio(f,P*A,Q*B)-ratio(f,(Q-P)**2*D,Q*Q*B*C)
         -ratio(f,(4*Q*B-P*A)*A*C,12*Q*B*D))
    return (B-A,D-A*C,signcheck,L if low else -15*D*L-ratio(15*D*f,2*A*A*C*C,45*D*D))

def transform(t,n):
    # Transform one axis by forward differences. Rotate to the next
    # axis, and perform a total of three transforms.
    for _ in range(3):
        out=[0]*(n**3)
        for ij in range(n*n):
            z=t[ij*n:ij*n+n]
            for k in range(n):
                out[k*n*n+ij]=z[0]
                z=[v-u for u,v in zip(z,z[1:])]
        t=out
    return t

def main():
    n=34
    for low in (True,False):
        table=[values(a+1,b+1,d+1,low) for a in range(n) for b in range(n) for d in range(n)]
        for col in range(4):
            c=transform([row[col] for row in table],n)
            assert c[0]>0 and min(c)>=0
            print('lower' if low else 'upper',col+1,'positive Newton coefficients',sum(v>0 for v in c))
    print('PASS. All forward differences at the origin are nonnegative through the degree bound.')

if __name__=='__main__':
    main()
