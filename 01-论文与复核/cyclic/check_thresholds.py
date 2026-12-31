"""Certify two 30-decimal enclosures for the equal-exponent thresholds.

All computations below use integers only.  J(a,b) represents [a/S,b/S].
An integer operand is embedded as a point.  Each division rounds outward.
None of the initial decimal constants are relied on without a sign test.
"""
from math import factorial
from fractions import Fraction
S = 10**90


class J:
    __slots__ = ("l", "r")

    def __init__(self, l, r):
        assert type(l) is int and type(r) is int and l <= r
        self.l, self.r = l, r

    def __neg__(self):
        return J(-self.r, -self.l)

    def __add__(self, b):
        b = point(b)
        return J(self.l+b.l, self.r+b.r)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-point(b))

    def __rsub__(self, b):
        return point(b) + (-self)

    def __mul__(self, b):
        b = point(b)
        vals = (self.l*b.l, self.l*b.r, self.r*b.l, self.r*b.r)
        return J(min(vals)//S, -((-max(vals))//S))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = point(b)
        assert b.l > 0
        vals = [(x*S,y) for x in (self.l,self.r) for y in (b.l,b.r)]
        return J(min(x//y for x,y in vals), max(-((-x)//y) for x,y in vals))

    def __rtruediv__(self, b):
        return point(b)/self


def point(t):
    if isinstance(t,J):
        return t
    assert type(t) is int
    return J(S*t, S*t)


def decimal(t):
    z = Fraction(t)*S
    assert z.denominator == 1
    return J(z.numerator,z.numerator)


def span(a,b):
    assert a.r <= b.l
    return J(a.l,b.r)


def logj(x):
    # log x = 2*sum_{k>=0} v^(2k+1)/(2k+1), v=(x-1)/(x+1).
    # For 1 <= x <= 2, v <= 1/3, so the discarded tail is
    # bounded by 3*(1/3)^(2N+1) < 1/S.
    assert S <= x.l <= x.r <= 2*S
    n = 110
    assert 3*S < 3**(2*n+1)
    v = (x-1)/(x+1)
    u = v*v
    y = point(0)
    for k in range(n-1,-1,-1):
        y = y*u + point(1)/(2*k+1)
    return 2*v*y + J(0,1)


def expj(x):
    # For 0 <= x <= 2, after degree N the series tail is at most
    # 2*2^(N+1)/(N+1)! by a geometric bound.
    n = 110
    assert 0 <= x.l <= x.r <= 2*S
    assert 2*S*2**(n+1) < factorial(n+1)
    y = point(1)
    for k in range(n,0,-1):
        y = 1+x*y/k
    return y + J(0,1)


def pw(x,p):
    return expj(p*logj(x))


def f3(p,t):
    u = pw(t,p)
    a = 2*t+1-t*t
    f = a*u*u-4*t*u+4*t-2
    df = (2-2*t)*u*u+2*p*a*u*u/t-4*(p+1)*u+4
    return f,df


def f4(p,t,y):
    v,w = pw(t,2*p),pw(t,p+1)
    a = 2*p+1
    h = 2*p/(p+1)
    b = (w+1)/2
    c = (v+1)/(2*pw(b,h))
    # (y/b)^(1/(p+1)) computed by splitting numerator and denominator.
    r = pw(y,1/(p+1))/pw(b,1/(p+1))
    cy = c*pw(y,h)
    q = (t+1)*r*(1+cy)/((y+1)*(y+1))
    hval = a*y-1-cy*(a-y)
    def tanh_v(z):
        return (z-1)/(z+1)
    deriv = tanh_v(t)-tanh_v(w)+(a*y-1)/(y+1)*(tanh_v(v)-tanh_v(w))
    return q-1,hval,deriv


def sign(name, val, positive):
    if positive:
        assert val.l > 0, (name, val.l, val.r)
    else:
        assert val.r < 0, (name, val.l, val.r)
    # Print conservative lower bounds on the distance from 0.
    lev = len(str(min(abs(val.l),abs(val.r))))-1-90
    print(name, ">= 10^" if positive else "<= -10^", lev,sep=" ")


def check():
    p3 = decimal("2.188686930773094588250829952217")
    p4 = decimal("1.997805241333980638965782834444")
    step = decimal("1e-30")
    a = decimal("1.1742782188117919962637312656431063888568")
    b = decimal("1.1742782188117919962637312656431063888570")
    sign("F3'(p-,a)",f3(p3,a)[1],True)
    sign("F3'(p-,b)",f3(p3,b)[1],False)
    sign("F3(p-,[a,b])",f3(p3,span(a,b))[0],False)
    sign("F3(p+,a)",f3(p3+step,a)[0],True)

    a = decimal("1.2143260420923782636317779188567386019501")
    b = decimal("1.2143260420923782636317779188567386019503")
    ya = decimal("1.110495861859815565238178219436831783024450301074178714707498")
    yb = decimal("1.110495861859815565238178219436831783024633065879361200553159")
    e = decimal("1e-60")
    for t,y,label in [(a,ya,"a"),(b,yb,"b")]:
        assert S < (y-e).l and (y+e).r < (2*p4+1).l
        sign("H4("+label+",y-)",f4(p4,t,y-e)[1],False)
        sign("H4("+label+",y+)",f4(p4,t,y+e)[1],True)
        sign("D4("+label+",[y-,y+])",f4(p4,t,span(y-e,y+e))[2],label=="a")
    # The optimizing y is increasing in t.
    sign("Q4(p-,[a,b],Y)-1",f4(p4,span(a,b),span(ya-e,yb+e))[0],False)
    # The upper-bound witness may use any y > 0.
    sign("Q4(p+,a,ya)-1",f4(p4+step,a,ya)[0],True)
    # Independent endpoint witness for p = 2.
    assert 2*11*(13+10)*(13**4+10**4+2*11**4)-(13**3+10**3+2*11**3)**2 == 677
    print("PASS. Both strict intervals have width exactly 10^(-30).")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Python assertions must be enabled.")
    check()

