"""Integer verification for the ordered three-entry contact equations.

Run with Python 3.9 or newer, alongside verify_information.py.
"""
from functools import lru_cache
from math import isqrt
from verify_information import (I, S, adjugate, dot, exp_at, moments_at,
                                require)

half = I(S//2)
one = I(S)
zero = I(0)
low = 70*S//100
high = 78*S//100


@lru_cache(maxsize=12000)
def exp_extended(v):
    if abs(v) <= 4*S:
        return exp_at(v)
    lo = exp_extended(v//2)[0]
    hi = exp_extended(-((-v)//2))[1]
    return lo*lo//S,-((-hi*hi)//S)


def exp(x):
    return I(exp_extended(x.l)[0],exp_extended(x.h)[1])


@lru_cache(maxsize=12000)
def moments(v):
    if abs(v) <= 4*S:
        return moments_at(v)
    a,b = exp_extended(v)
    x,y = (a,b) if v > 0 else (b,a)
    return ((x-S)*S//v, -((-(y-S)*S)//v),
            ((v-S)*x+S*S)*S//(v*v),
            -((-((v-S)*y+S*S)*S)//(v*v)))


def E(x):
    return I(moments(x.l)[0],moments(x.h)[1])


def D(x):
    return I(moments(x.l)[2],moments(x.h)[3])


def root(x):
    require(x.l>0,"positive radical")
    l,h = isqrt(x.l*S),isqrt(x.h*S)
    return I(l,h+int(h*h<x.h*S))


def evaluate(box,mode,jac):
    L,z,t,p = box
    if mode < 2:
        u = p
        a = 1-2*u+(1-4*z)*u.square()
        if a.l <= S//10:
            return None,None
        d = root(a)
        T = (1-u+d)*half
        V = z*u.square()/T
        if jac:
            dd = (u-1-4*z*u)/d
            t0 = -u.square()/d
            deriv = ((zero,t0,-t0),(one,(dd-1)*half,(-1-dd)*half))
    else:
        d = p
        a = 1-d.square()
        w = root(1+(4*z-1)*a)
        u = a/(1+w)
        T,V = (1-u+d)*half,(1-u-d)*half
        if jac:
            u0 = -2*u.square()/w
            u1 = -d/w
            deriv = ((u0,-u0*half,-u0*half),(u1,(1-u1)*half,(-1-u1)*half))
    R = 1+u
    y = zero,t,one
    weights = one,exp(-R*L*t),exp(-R*L)
    total = sum(weights)
    rho = [a/total for a in weights]
    mu = rho[1]*t+rho[2]
    f,J = [],[]
    for i in range(3):
        a,b = (i+1)%3,(i+2)%3
        x,h = y[i]-y[a],y[i]-y[b]
        xv,ht = V*L*x,T*L*h
        F = x*E(xv)+h*E(ht)
        va,vb = -u*L*x,-u*L*h
        ha,hb = -x*E(va),-h*E(vb)
        H = rho[a]*ha+rho[b]*hb
        fi = H*(2+R*L*H)+z*F
        f.append(fi)
        if not jac:
            continue
        if fi.l>0 or fi.h<0:
            return False,None
        M = rho[a]*ha*(y[a]-mu)+rho[b]*hb*(y[b]-mu)
        N = rho[a]*x.square()*D(va)+rho[b]*h.square()*D(vb)
        hl,hu = -R*M+u*N,L*(N-M)
        dx,dh = (i==1)-(a==1),(i==1)-(b==1)
        m1 = zero if i==1 else (ha if a==1 else hb)
        ht0 = -dx*rho[a]*exp(va)-dh*rho[b]*exp(vb)-R*L*rho[1]*(m1-H)
        e1,e2 = x.square()*D(xv),h.square()*D(ht)
        c = 2*(1+R*L*H)
        du = c*hu+L*H.square()
        q = [zu*du+z*L*(zv*e1+zt*e2) for zu,zt,zv in deriv]
        J.append([c*hl+R*H.square()+z*(V*e1+T*e2), F+q[0],
                  c*ht0+z*(dx*exp(xv)+dh*exp(ht)), q[1]])
    return f,J


def trim(box,mode):
    L,z,t,p = box
    R = S+p.l if mode < 2 else S
    if L.l*z.l*R > S**3:
        return None,0
    f,J = evaluate(box,mode,True)
    if f is None:
        return box,-1
    if f is False:
        return None,0
    center = [v.mid() for v in box]
    radius = [v.rad() for v in box]
    F,_ = evaluate([I(v) for v in center],mode,False)
    require(F is not None,"valid midpoint")
    for a,row in zip(F,J):
        if max(a.l,-a.h)*S > sum(x.mag()*r for x,r in zip(row,radius)):
            return None,0
    det,A = adjugate([row[:3] for row in J])
    if det == 0:
        return box,0
    cols = list(zip(*J))
    valid = True
    out=[]
    for i,row in enumerate(A):
        lo,hi = dot(row,F)
        width=norm=0
        for j,col in enumerate(cols):
            a,b = dot(row,col)
            c = det if i==j else 0
            m = max(abs(c-a),abs(c-b))
            width += m*radius[j]
            if j<3:
                norm += m
        if norm >= det:
            valid=False
        l = max(box[i].l,center[i]-(S*hi+width+det-1)//det)
        h = min(box[i].h,center[i]-(S*lo-width)//det)
        if h < l:
            return None,0
        out.append(I(l,h))
    if valid and out[0].h<12*S and out[1].l>low and out[1].h<high:
        return None,1
    return out+[p],0


def check(mode):
    p = [I(-S,0),I(0,28*S//100),I(0,56*S//100)][mode]
    start = [I(0,12*S),I(low,high),I(0,S),p]
    scales = [2,4,3,[5,2,1][mode]]
    def norm(box):
        return sum(v.rad()*a for v,a in zip(box[:3],scales))
    stack=[(start,0)]
    tests=good=retry=depth=0
    while stack:
        box,n = stack.pop()
        tests += 1
        depth = max(depth,n)
        require(n<80,"unresolved box")
        new,v = trim(box,mode)
        if new is None:
            good+=v
        elif norm(new)*25 <= 18*norm(box) and norm(box)>0:
            retry+=1
            stack.append((new,n+1))
        else:
            dims=[u.rad()*a if v>=0 or j in (1,3) else 0
                  for j,(a,u) in enumerate(zip(scales,new))]
            i=dims.index(max(dims))
            left,right=new[:],new[:]
            b=new[i]
            left[i],right[i]=I(b.l,b.mid()),I(b.mid(),b.h)
            stack.extend([(left,n+1),(right,n+1)])
    print(f"mode {mode}: {tests} boxes, {good} regular, {retry} retries, "
          f"depth {depth}",flush=True)


if __name__=="__main__":
    for m in range(3):
        check(m)
