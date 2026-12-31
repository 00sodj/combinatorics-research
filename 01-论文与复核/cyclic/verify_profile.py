"""Integer verification of monotonicity in three-analytic.tex.

Uses the grid and elementary enclosures from verify_information.py
and verify_unique.py. The continuation tests only require standard Python.
"""
from functools import lru_cache
from math import comb
from verify_unique import (I, S, require, one, zero, half, root, exp,
                           exp_extended, evaluate, adjugate, dot)

@lru_cache(maxsize=4096)
def moments(v, n):
    """Enclose integral x^j exp(v*x/S) dx over [0,1] for 0 <= j <= n."""
    out = []
    if abs(v) <= S//4:
        # Taylor degree 34, evaluated by Horner with an outward bound.
        for j in range(n+1):
            a = b = 0
            for k in range(34, -1, -1):
                if v < 0:
                    a, b = b, a
                m, r = j+k+1, (k+1)*S
                a, b = S//m + v*a//r, -((-S)//m) - ((-v*b)//r)
            out.append((a-1, b+1))
    else:
        a,b = exp_extended(v)
        x = y = S
        for j in range(n+1):
            if j:
                x,y = j*x,j*y
            l,h = a-y,b-x
            if v < 0:
                l,h = h,l
            x,y = l*S//v,-((-h*S)//v)
            out.append((x,y))
    return out


def div(x, k):
    return I(x.l//k,-((-x.h)//k))


class Jet:
    """Intervals for the normalized derivatives through order n."""
    __slots__ = 'c',

    def __init__(self, c):
        self.c = c

    def __add__(self, t):
        c = self.c
        if not isinstance(t,Jet):
            return Jet([c[0]+t]+c[1:])
        return Jet([a+b for a,b in zip(c,t.c)])

    __radd__ = __add__

    def __neg__(self):
        return Jet([-a for a in self.c])

    def __sub__(self,t):
        return self+(-t)

    def __rsub__(self,t):
        return (-self)+t

    def __mul__(self,t):
        c = self.c
        if not isinstance(t,Jet):
            return Jet([x*t for x in c])
        d = t.c
        return Jet([sum((c[i]*d[k-i] for i in range(k+1)), zero)
                    for k in range(len(c))])

    __rmul__ = __mul__

    def __truediv__(self,t):
        d = t.c
        out = []
        for k,x in enumerate(self.c):
            s = sum((out[j]*d[k-j] for j in range(k)),zero)
            out.append((x-s)/d[0])
        return Jet(out)

    def sqrt(self):
        c = self.c
        out = [root(c[0])]
        for k in range(1,len(c)):
            s = sum((out[j]*out[k-j] for j in range(1,k)),zero)
            out.append((c[k]-s)/(2*out[0]))
        return Jet(out)

    def exponential(self):
        c = self.c
        out = [exp(c[0])]
        for k in range(1,len(c)):
            s = sum((j*c[j]*out[k-j] for j in range(1,k+1)),zero)
            out.append(div(s,k))
        return Jet(out)

    def moment(self):
        c = self.c
        n = len(c)-1
        a,b = moments(c[0].l,n),moments(c[0].h,n)
        out = [I(a[-1][0],b[-1][1])]
        d = [j*x for j,x in enumerate(c)]
        for j in range(n-1,-1,-1):
            nxt = [I(a[j][0],b[j][1])]
            for k in range(1,n-j+1):
                s = sum((d[i]*out[k-i] for i in range(1,k+1)),zero)
                nxt.append(div(s,k))
            out = nxt
        return Jet(out)


def equations(X, mode):
    L,z,t,p = X
    if mode < 2:
        u = p
        d = (1-2*u+(1-4*z)*u*u).sqrt()
        T = (1-u+d)*half
        V = z*u*u/T
    else:
        d = p
        a = 1-d*d
        u = a/(1+(1+(4*z-1)*a).sqrt())
        T,V = (1-u+d)*half,(1-u-d)*half
    R = 1+u
    y = [0,t,1]
    weights = [1,(-R*L*t).exponential(),(-R*L).exponential()]
    total = sum(weights)
    out = []
    for i in range(3):
        a,b = (i+1)%3,(i+2)%3
        x,h = y[i]-y[a],y[i]-y[b]
        D = x*(V*L*x).moment()+h*(T*L*h).moment()
        H = -(weights[a]*x*(-u*L*x).moment()+weights[b]*h*(-u*L*h).moment())/total
        out.append((H*(2+R*L*H)+z*D).c)
    return out


def inverse(X, mode):
    rows = []
    for j in range(3):
        inputs = [Jet([I(v),one if i==j else zero]) for i,v in enumerate(X)]
        vals = equations(inputs,mode)
        rows.append([a[1] for a in vals])
    det,A = adjugate(list(zip(*rows)))
    require(det > 0, "invertible midpoint")
    return det,A


def newton(x, p, mode):
    X = x[:3]+[p]
    for i in range(12):
        f = [a[0] for a in equations([Jet([I(v)]) for v in X], mode)]
        det,A = inverse(X,mode)
        if max(v.mag() for v in f) < 10**8:
            return X,det,A
        for j,row in enumerate(A):
            a,b = dot(row,f)
            X[j] -= ((a+b)*S)//(2*det)
    raise ArithmeticError("Newton prediction failed")


def predict(X, det, A, n, mode):
    """Taylor polynomial approximating the solution as a function of p."""
    c = [[v] for v in X]
    for k in range(1,n):
        for i in range(4):
            c[i].append(S if (i==3 and k==1) else 0)
        out = equations([Jet(list(map(I,row))) for row in c],mode)
        f = [row[k] for row in out]
        for j,row in enumerate(A):
            a,b = dot(row,f)
            c[j][k] = -((a+b)*S//(2*det))
    return c


def halo(radius):
    return I(-radius,radius)


def ceiling(a,b):
    return -((-a)//b)


def poly(c,r,d=0):
    """Enclose the polynomial (d=0) or first derivative (d=1) by Horner."""
    val = zero
    for i in range(len(c)-1,d-1,-1):
        z = c[i] if isinstance(c[i],I) else I(c[i])
        val = halo(r)*val + (z if d==0 else i*z)
    return val


def input_jets(c,r,eps,n):
    """Intervals for q-derivatives of c(q)+eta with eta held fixed."""
    out = []
    for i,row in enumerate(c):
        a = [poly([comb(j,k)*row[j] for j in range(k,len(row))],r)
             for k in range(n+1)]
        if i<3:
            a[0] = a[0]+halo(eps)
        out.append(Jet(a))
    return out


def contraction(box,det,A,mode):
    f,J = evaluate(box,mode,True)
    require(type(f) is list, "a posteriori box for Jacobian")
    cols = list(zip(*J))[:3]
    # Return an upper bound on det times ||I-K J||_infinity.
    return max(sum(max(abs((det if i==j else 0)-v) for v in dot(row,col))
                   for j,col in enumerate(cols)) for i,row in enumerate(A))


def residual_adjusted(c,r,eps,n,mode,A):
    """Bound K f(X(q),p) and K d_q f(X(q)+eta,p) over a parameter segment."""
    whole = equations(input_jets(c,r,eps,n),mode)
    center = equations(input_jets(c,0,0,n-1),mode)
    thick = equations(input_jets(c,0,eps,n-1),mode)
    res = [poly(a+[b[-1]],r) for a,b in zip(center,whole)]
    slope = [poly(a+[b[-1]],r,1) for a,b in zip(thick,whole)]
    def err(v):
        return max(max(abs(a) for a in dot(row,v)) for row in A)
    return err(res),err(slope)


def curvature(box,c,r,det,A,con,err,mode):
    slopes = [poly(row,r,1)+halo(err) for row in c[:3]]+[one]
    vals = equations([Jet([x,y,zero]) for x,y in zip(box,slopes)],mode)
    h = [2*a[2] for a in vals]
    v = [dot(row,h) for row in A]
    b = max(abs(w) for row in v for w in row)
    # The infinity norm of the inverse applied to h is at most b/(det-con).
    return -v[1][1]*(det-con)>con*b


def segment(c,r,det,A,mode,eps,n):
    box = [poly(row,r)+(halo(eps) if i<3 else zero) for i,row in enumerate(c)]
    require(box[0].l>0 and box[0].h<12*S and box[1].l>70*S//100
            and box[1].h<78*S//100,"strict parameter bounds")
    require(c[2][0]>eps and c[2][0]<S-eps,"interior central order")
    con = contraction(box,det,A,mode)
    if con >= det:
        return False
    res,slope = residual_adjusted(c,r,eps,n,mode,A)
    if S*res >= eps*(det-con):
        return False
    err = ceiling(S*slope,det-con)
    spread,speed,order = [poly(row,r,1)+halo(err) for row in c[:3]]
    if mode < 2:
        return spread.h < 0 and speed.h < 0 and order.l > 0
    if spread.l <= 0 or order.h >= 0:
        return False
    if box[3].l == 0:
        return curvature(box,c,r,det,A,con,err,mode)
    return speed.l > 0


def extrapolate(c,shift):
    def value(row):
        y = 0
        for v in reversed(row):
            y = v+y*shift//S
        return y
    return [value(row) for row in c[:3]]


def check(mode):
    """Cover both whole chart domains by contiguous closed segments."""
    n = 7
    eps = S//10**15
    unit = S//10**8
    if mode == 0:
        a,b,r = -S,28*S//100,S//10000
        x = [323835,75000,27264]
    else:
        a,b,r = 0,56*S//100,S//10**7
        x = [51227,70773,100000]
    x = [v*S//100000 for v in x]
    prev,steps,retries,run = None,0,0,0
    while a < b:
        r = min(r,(b-a)//2)
        require(r>0,"positive segment length")
        p = a+r
        if prev:
            x = extrapolate(prev,p-prev[-1][0])
        X,det,A = newton(x,p,mode)
        c = predict(X,det,A,n,mode)
        if segment(c,r,det,A,mode,eps,n):
            a += 2*r
            prev = c
            steps += 1
            run += 1
            if steps==1 and mode==2:
                r = S//1000
            elif run==20:
                r = (r*5//(4*unit))*unit
                run = 0
        else:
            retries += 1
            run = 0
            r = (r//(2*unit))*unit
    print(f"mode {mode}: {steps} certified segments and {retries} retries",flush=True)


if __name__ == "__main__":
    check(0)
    check(2)
