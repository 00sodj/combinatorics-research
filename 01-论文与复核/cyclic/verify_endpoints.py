"""Exact arithmetic for the large-exponent endpoints in cyclic-boundary.tex.

Requires verify_information.py in the same directory. Standard library only.
All displayed decimals in the proof are bounded using integers or Fractions.
"""
from fractions import Fraction as F
from functools import lru_cache
from verify_information import I, S, require


def fixed(text):
    v = F(text)*S
    require(v.denominator == 1, "grid point")
    return I(v.numerator)


@lru_cache(None)
def atom(v):
    """Outward bounds for log(v/S) with 1 <= v/S <= 2."""
    require(S <= v <= 2*S, "reduced argument")
    t = F(v-S,v+S)
    u = t*t
    z = F(0)
    for j in reversed(range(56)):
        z = F(1,2*j+1)+z*u
    lo = 2*t*z
    hi = lo+2*t**113/(113*(1-u))
    return I(lo*S//1,-((-hi*S)//1))


def log_at(v):
    require(v > 0,"positive logarithm input")
    if v <= 2*S:
        k = 0
        while v < S:
            v *= 2
            k -= 1
        return atom(v)+k*atom(2*S)
    # These calls have small arguments, but avoid divisions on the grid.
    r = I(S)/I(v)
    return -log_interval(r)


def log_interval(x):
    return I(log_at(x.l).l,log_at(x.h).h)


two = I(2*S)
one = I(S)


def A(x):
    return (log_interval(1+x)-log_interval(1-x))/two


def B(x):
    return -log_interval(1-x.square())/two


def L(x):
    return 1+B(x)-A(x)/x


def J(x):
    return x*A(x)


def Jp(x):
    return A(x)+x/(1-x.square())


def objective(r,t,a):
    value = J(r)+J(t)-a*r*t*(L(r)-L(t))
    dr = Jp(r)-a*t*(B(r)-L(t))
    dt = Jp(t)-a*r*(L(r)-B(t))
    return value,dr,dt


def decimal_bracket(x,lower):
    c = fixed(lower)
    step = S//(10**len(lower.split(".")[-1]))
    require(c.l < x.l <= x.h < c.h+step,"decimal enclosure")
    print(*x.show(len(lower.split(".")[-1])))


def cubic_root(a,b):
    def f(x):
        return ((49*x-147*S)*x+126*S*S)*x-27*S**3
    a,b = fixed(a).l,fixed(b).h
    require(f(a)*f(b)<0,"root bracket")
    while b-a > 1:
        m = (a+b)//2
        if f(a)*f(m) < 0:
            b = m
        else:
            a = m
    require(f(a)*f(b)<0,"isolated root")
    return I(a,b)


def endpoint_three():
    X = [cubic_root("1.6","1.7"),cubic_root("1","1.1"),cubic_root(".3",".4")]
    P = [7*x.square()/I(27*S) for x in X]
    logs = list(map(log_interval,P))
    c = [P[i]*7*x*X[(i+1)%3]/I(27*S) for i,x in enumerate(X)]
    first = sum(logs)/I(3*S)
    fu = first-3*sum(t*(logs[j]+logs[(j+1)%3]) for j,t in enumerate(c))/two
    fd = 3*sum(t*(logs[j]-logs[(j+1)%3]) for j,t in enumerate(c))/two
    require(fd.l>0,"strict contact slope")
    print("M3")
    decimal_bracket(1-2*fu/fd,"4.368582244076731808118638408822")


def elementary():
    a = F(93,100)
    v = F(11,20)
    f,df = 1+v*v,2*v
    for k in range(1,11):
        b = a**(2*k)/(2*k+1)
        f += b*(1+v**(2*k+2)-11*v*(1-v**(2*k))/k)
        df += b*((2*k+2)*v**(2*k+1)-11*(1-(2*k+1)*v**(2*k))/k)
        require(f-df*df/4>F(13,1000),"ten Taylor polynomials")
    r = fixed(".93")
    lo,hi = fixed(".35"),fixed(".61")
    require(S<B(r).l<=B(r).h<fixed("1.001").l,"B(0.93)")
    require(B(hi).h<fixed(".24").l,"B(0.61)")
    require(L(r).l>fixed(".217").l,"L(0.93)")
    require((1-atom(2*S)).h<fixed(".307").l,"L(1)")
    require((B(lo)+Jp(lo)/(6*r)).h<fixed(".203").l,"lower t test")
    require((B(hi)+Jp(hi)/I(22*S)).l>fixed(".309").l,"upper t test")
    require(objective(fixed(".963"),fixed(".55"),fixed("22"))[0].h<0,
            "upper witness")
    edges = [35,40,45,50,55,58,61]
    x = 1-a*a
    for i,j in zip(edges,edges[1:]):
        l,h = F(i,100),F(j,100)
        rr = 2-22*a*h*x
        rt = 22*x*(F(1001,1000)-l*l/2)
        tt = 2/(1-l*l)**2+22*a*l/(1-l*l)
        require(rr>0 and rr*tt-rt*rt>F(9,10),"Hessian determinant")
    require(2+2/(1-h*h)**2+22*h/(1-h*h)<29,"Hessian trace")
    print("ten Taylor and six determinant bounds verified")


def endpoint_four():
    r = fixed(".963002186161579043557764649847673431876")
    t = fixed(".552684915118666271460863927279947327927")
    lower = fixed("21.982737500093180801549779488955")
    upper = lower+fixed(".000000000000000000000000000001")
    value,dr,dt = objective(r,t,lower)
    require((value-20*(dr.square()+dt.square())).l>0,"strict lower tangency")
    require(objective(r,t,upper)[0].h<0,"strict upper tangency")
    g = I(lower.l,upper.h)
    print("M4",*g.show(30))
    _,dr,dt = objective(r,t,g)
    radius = 40*(dr.mag()+dt.mag())
    require(radius< S//10**26,"location from gradient")
    radius = I(-radius,radius)
    r,t = r+radius,t+radius
    print("r",*r.show(24))
    print("t",*t.show(24))
    p = [x/I(4*S) for x in (1+r,1-t,1-r,1+t)]
    Ls = list(map(log_interval,p))
    f2 = I(0)
    for j,x in enumerate(p):
        k = (j+1)%4
        a = ((g-1)*Ls[j]-(g+1)*Ls[k])/two
        f2 += x*p[k]*sum((a+y).square() for y in Ls)
    slope = -(f2+(g*r*t).square()/two)/(r*t*(L(r)-L(t)))
    print("slope")
    decimal_bracket(slope,"-1583.254151192583076110")


if __name__=="__main__":
    endpoint_three()
    elementary()
    endpoint_four()

