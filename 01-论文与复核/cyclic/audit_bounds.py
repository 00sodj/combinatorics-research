"""Exact cross-checks of endpoint algebra, strict margins, and chart overlap.

Independent of the production verifiers. Uses only the standard library.
"""
from fractions import Fraction as Q
from math import factorial
from itertools import product


def test(p, name):
    if not p:
        raise ArithmeticError(name)


def e_low(x, n):
    return sum(x**j / Q(factorial(j)) for j in range(n+1))


def quartic():
    # Both identities below have degree at most six in each variable.
    # Pointwise agreement on a 7 x 7 x 7 integer grid proves them identically.
    for a,b,m in product(range(-3,4), repeat=3):
        v = [a,b,-a-b]
        x = [m+t for t in v]
        S = sum(t*t for t in v)
        W = sum(t**3 for t in v)
        D = sum(t*t*(v[(j+1)%3]-v[j-1]) for j,t in enumerate(v))
        H = sum(t*t for t in x)**2-3*sum(t**3*x[(j+1)%3] for j,t in enumerate(x))
        test(2*(3*W*W+D*D)==S**3,"depressed cubic")
        test(8*S*H==3*(2*S*m+W-3*D)**2+(9*W+D)**2,"quartic SOS")
    def f(x):
        return ((49*x-147)*x+126)*x-27
    for i in (3,10,16):
        test(f(Q(i,10))*f(Q(i+1,10))<0,"cubic intervals")
    print("Three-variable quartic: both identities and all cubic brackets passed")


def radius(u,z):
    return (1-u)**2-4*z*u*u


def middle(n,zmin,zmax,left,right,dmax):
    # radius is concave in u on these strips and decreases in z.
    test(min(radius(left,zmax),radius(right,zmax))>Q(1,10),"radicand")
    test(radius(right,zmin)<dmax*dmax,"right chart overlap")
    test(0<right<1 and 0<dmax<1,"ordering")
    print(n,"entries: radicals positive, chart overlap strict")


def three():
    zmin,zmax = Q(".70"),Q(".78")
    middle(3,zmin,zmax,-1,Q(".28"),Q(".56"))
    lo,hi = -1,Q(-7,8)
    # The derivative -2+2*(1-4*z)*u is positive throughout this subinterval.
    test(-2+2*(1-4*zmin)*hi>0,"endpoint monotonicity")
    dmin,dmax = Q(".93"),Q("1.2")
    test(radius(lo,zmax)>dmin*dmin,"minimum d")
    test(radius(hi,zmin)<dmax*dmax,"maximum d")
    T = (1-lo+dmax)/2
    test(T==Q("1.6") and zmin*hi*hi/T>Q(1,3),"powers")
    test(1/((1+hi)*zmin)<12,"quadratic exclusion")
    test(e_low(Q(2),7)>6 and 12*dmin/2>2+2*T,"short first step")
    test(1+1/e_low(Q(2),7)+1/e_low(Q(12),7)<Q("1.14"),"normalizer")
    test(e_low(Q("1.25"),7)>Q("3.42"),"remaining logarithm")
    test((4/dmin+4/dmin**2)*Q("1.25")<12,"logarithmic exclusion")
    print("Three-variable spread and endpoint comparisons passed")


def four():
    zmin,zmax = Q("1.001"),Q("1.009")
    middle(4,zmin,zmax,Q("-.95"),Q(".30"),Q(".40"))
    test(2/(Q(".30")*zmin)<7,"quadratic exclusion")
    for a,b,e in [(".02",".05",400),(".05",".25",160),(".25",".30",32)]:
        test(e_low(7*(1-Q(b)),10)>e>=4*(2-Q(a))/Q(a),"logarithmic exclusion")
    C = Q("11.625")
    test(e_low(7*Q(".98"),10)>8*C*(2+7),"left endpoint exclusion")
    test(Q(".98")>Q(1,9),"logarithmic derivative")
    p = Q("2.70")
    R = (p*p-1)/125
    test(R==Q(".05032") and R-1>Q("-.95"),"left chart coverage")
    for beta in (Q("21.55"),Q("22.25")):
        alpha = beta/p
        test(R*(3+alpha**2)<Q("3.57"),"left radicand")
        z = 1+R*(1-R*(3+alpha**2)/4)/(1-R)**2
        test(zmin<Q("1.00602")<z<Q("1.00898")<zmax,"left overlap")
    test(1-C*R>0,"positive endpoint powers")
    for p,u in [("2.49","-.9583992"),("2.59","-.9543352")]:
        test(Q(p)**2==1+125*(1+Q(u)),"peak window mapping")
    test((Q("2.59369")**2-1)/125-1<Q("-.95")<Q("-.600200"),"tie order")
    test(Q(".30")<Q("0.33284"),"chart range")
    M,m=Q("-.956319740241981069421116"),Q("-.419563621371119562080384")
    eps=Q(1,10**23)
    test(Q("-.9583992")<M-eps<M+eps<Q("-.9543352"),"maximum bracket")
    test(Q("-.425")<m-eps<m+eps<Q("-.415"),"minimum bracket")
    test(1<Q("1.001948636672010436545182606")<Q("1.0028809672762913941225344823"),
         "minimum and information level")
    test(Q("1.0028809672762913941225344824") < 1/Q(".997805241334")**2
         < 1/Q(".997805241333")**2 < Q("1.006978418854799872817518648"),
         "information, symmetric and global maximum levels")
    # The feasible left endpoint for the disconnected quadratic slices
    # is to the left of the maximum, using z < 1.003.
    test((1+Q(1,1)/(-M+eps))**2>4*Q("1.003"),"quadratic slice ordering")
    print("Four-variable spread, chart ranges, levels and turning windows passed")


def arithmetic():
    for bits,n in ((41,16),(42,17)):
        S = 2**bits
        test(3*S<factorial(n+1),"Taylor error")
        test((n+2)*factorial(n)<2**63,"denominator fit")
        test((n+1)*(S+2)+1<2**47,"Horner intermediate fit")
        test(64*S*2**47<2**127,"Horner product fit")
        test(1_006_977*S<2**63,"decimal comparison fit")
    test(2*10**42<2**33*factorial(33),"Python exponential tail")
    test(2*10**42<4**35*factorial(35),"Python moment tail")
    print("Dyadic ranges and Taylor remainder estimates passed")


if __name__=="__main__":
    quartic()
    three()
    four()
    arithmetic()
