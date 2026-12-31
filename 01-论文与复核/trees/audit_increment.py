"""Second, exact-rational box proof of the infinite comparison.

No import from check_last. No rounding to a mesh. The increment keeps all
terms of the cubic polynomial, without a monotonicity estimate for B or L.
Splitting, range of c, fractional part and w computation differ as well.
"""
from fractions import Fraction as R
from collections import Counter
from math import floor


class Box:
    def __init__(self, lo, hi=None):
        if isinstance(lo, Box):
            self.lo, self.hi = lo.lo, lo.hi
        else:
            self.lo = R(lo)
            self.hi = R(lo if hi is None else hi)
        if self.lo > self.hi:
            raise ValueError("reversed interval")

    def __add__(self, other):
        if not isinstance(other, Box):
            return Box(self.lo+other, self.hi+other)
        return Box(self.lo+other.lo, self.hi+other.hi)

    __radd__=__add__

    def __neg__(self):
        return Box(-self.hi,-self.lo)

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        if not isinstance(other, Box):
            if other >= 0:
                return Box(self.lo*other, self.hi*other)
            return Box(self.hi*other, self.lo*other)
        if self.lo >= 0:
            x = self.lo if other.lo >= 0 else self.hi
            y = self.hi if other.hi >= 0 else self.lo
            return Box(x*other.lo,y*other.hi)
        if self.hi <= 0:
            return -((-self)*other)
        if other.lo >= 0 or other.hi <= 0:
            return other*self
        return Box(min(self.lo*other.hi,self.hi*other.lo),
                   max(self.lo*other.lo,self.hi*other.hi))

    __rmul__=__mul__

    def __truediv__(self, other):
        if isinstance(other, Box):
            if other.lo <= 0:
                raise ValueError("nonpositive denominator")
            return self*Box(1/other.hi,1/other.lo)
        return self*R(1,other)

    def __rtruediv__(self, other):
        return Box(other)/self

    def __pow__(self,k):
        if self.lo < 0 or k < 0:
            raise ValueError("power outside intended domain")
        return Box(self.lo**k,self.hi**k)

    def width(self):
        return self.hi-self.lo

    def halves(self):
        mid = (self.lo+self.hi)/2
        return Box(self.lo,mid),Box(mid,self.hi)


def W(u):
    if not 0 <= u.lo <= u.hi <= 1:
        raise ValueError("phase outside interval")
    p=u.lo*(1-u.lo)
    q=u.hi*(1-u.hi)
    return Box(min(p,q),R(1,4) if 2*u.lo<=1<=2*u.hi else max(p,q))


def frac(u):
    l,r = floor(u.lo), floor(u.hi)
    if l==r:
        return u-l
    return Box(0,1)


C=Box(R(577350269189625,10**15),R(577350269189626,10**15))
if not 3*C.lo**2 < 1 < 3*C.hi**2:
    raise ArithmeticError("bad c")
a=C/4
b=(3-2*C)/30
P=(6+37*C)/60
Q=(-219+266*C)/3150
b0=(-369+622*C)/9450
b1=(-350-493*C)/2100
b20=(-32-23*C)/160
b30=-25*C/128
e=(-84+65*C)/30


def coefficients(u):
    w = W(u)
    return C*(7+16*w)/32, b20+e*w, b30-C*(8*u+1)*w/8


def cubic(g,b2,b3):
    return b0+g*(b1+g*(b2+g*b3))


def lower(g):
    return -(2+11*g)/20


def upper(g):
    return (2+5*g+60*g**4)/50


def test(s,g,u):
    c2,f2,f3 = coefficients(u)
    R0=1+g*s**2
    v=g/R0
    if v.lo < R(1,5) or v.hi > R(9,10):
        raise ArithmeticError("increment outside domain")
    z=u+s
    z=Box(z.lo,min(1,z.hi))
    y=1-u-z
    # Cubic variation first changes g while freezing the old phase u,
    # then changes u at the new v.  No discarded terms.
    p1=(a-P*s)/R0+(C*y/2-c2*g*s*(1+R0))/R0**2
    p2=-s**2/R0*(b1+(v+g)*f2+(v**2+v*g+g**2)*f3)
    p3=s/R0**2*(e*y-C*v*(W(u)+(z+R(1,8))*y))
    p4=s*(lower(v)-upper(g))/g**2
    if (p1+p2+p3+p4).lo > 0:
        return 0
    oldB=cubic(g,f2,f3)
    oldU=upper(g)
    for d in (-1,1,-2,2,-3,3,-4,4,-5,5):
        r=1+s*d
        v=g*r**2
        if v.lo < R(1,5) or v.hi > R(9,10):
            continue
        new=frac(u-d/(r*g))
        cp,h2,h3=coefficients(new)
        x=d*(b/r-a*g)+g**2*(r**2*cp-c2)-Q*d*s*(r+1)/r**2
        y=s*(cubic(v,h2,h3)/r**3-oldB)+s**2*(lower(v)/r**4-oldU)
        if (x+y).lo > 0:
            return d
    return None


def certify():
    counts=Counter()
    maxdepth=0
    start=(Box(0,R(1,110)),Box(R(2209,10000),R(8464,10000)),Box(0,1))
    todo=[(start,0)]
    while todo:
        (s,g,u),depth=todo.pop()
        maxdepth=max(depth,maxdepth)
        if s.lo+u.lo>1:
            counts['empty']+=1
            continue
        # Trim both dependent coordinates before computing the test.
        s=Box(s.lo,min(s.hi,1-u.lo))
        u=Box(u.lo,min(u.hi,1-s.lo))
        choice=test(s,g,u)
        if choice is not None:
            counts[choice]+=1
            continue
        if depth>48:
            raise ArithmeticError("unresolved",s.lo,g.lo,u.lo)
        widths=[9*s.width(),6*g.width(),u.width()]
        i=widths.index(max(widths))
        cell=(s,g,u)
        for half in cell[i].halves():
            todo.append((cell[:i]+(half,)+cell[i+1:],depth+1))
    print("Fully rational subdivision:",sum(counts.values()),"maximum depth",maxdepth)
    print(counts)

if __name__=="__main__":
    certify()
