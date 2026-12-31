"""Integer proof of the derivative signs and both turning points.

Run with Python 3.9 or newer beside verify_information.py, verify_unique.py
and verify_profile.py. No external libraries or stored numerical inputs.
"""
from math import comb
from verify_information import I, S, adjugate, dot, require
from verify_unique import zero, one, half, root
from verify_profile import Jet, halo, ceiling

# 0: middle with u free. 1: local maximum window, again with u free.
# 2: d free. 3: near the left endpoint, p=sqrt(1+125R) free.
mode = 0


def equations(X):
    """Contact equations at y=(0,t,1,v), allowing continuation across ties."""
    L,z,t,v,p = X
    if mode!=3:
        if mode==2:
            d = p
            a = 1-d*d
            u = a/(1+(1+(4*z-1)*a).sqrt())
            T,V = (1-u+d)*half,(1-u-d)*half
        else:
            u = p
            d = (1-2*u+(1-4*z)*u*u).sqrt()
            T = (1-u+d)*half
            V = z*u*u/T
        R = 1+u
        y = [0,t,1,v]
        weights = [1]+[(-R*L*w).exponential() for w in y[1:]]
        total = sum(weights)
        out = []
        for i in range(4):
            a,b = (i+1)%4,(i-1)%4
            x,h = y[i]-y[a],y[i]-y[b]
            D = x*(V*L*x).moment()+h*(T*L*h).moment()
            H = sum(weights[j]*(w-y[i])*(-u*L*(y[i]-w)).moment()
                    for j,w in enumerate(y) if j!=i)/total
            out.append((H*(2+R*L*H)+z*D).c)
        return out
    R,alpha = (p*p-1)*I(S//125),z/p
    tau,sigma = (alpha-1)*half,-(alpha+1)*half
    T,V = 1+R*tau,1+R*sigma
    y = [0,t,1,v]
    a = [(-L*k).exponential() for k in y]
    w = [(-R*L*k).exponential() for k in y]
    Z,W = sum(a),sum(w)
    c = [k*(-L*k).moment() for k in y]
    K = sum(c)
    B = [(K-4*k)/Z for k in c]
    alt = B[1]+B[3]
    U = -sum(k*(-R*L*k).moment() for k in y)
    J = []
    for i in range(4):
        j,k = (i+1)%4,(i-1)%4
        h1,h2 = -tau*y[i]-sigma*y[j], -sigma*y[i]-tau*y[k]
        q = sum(w[a]*(1-R)*(y[i]-b)*(L*(1-R)*(y[i]-b)).moment()
                for a,b in enumerate(y) if i!=a)
        v1 = a[j]*T*(U+W*h1*(R*L*h1).moment())
        v2 = a[k]*V*(U+W*h2*(R*L*h2).moment())
        J.append(q/W+(v1+v2)/Z+tau*B[j]+sigma*B[k])
    return [s.c for s in [alt+R*J[0],J[0]-J[2],J[1]-J[3],sum(J)]]


def jacobian(X):
    cols = []
    for j in range(4):
        jets = [Jet([v,one if i==j else zero]) for i,v in enumerate(X)]
        cols.append([a[1] for a in equations(jets)])
    return cols


def newton(x,u):
    X = x[:4]+[u]
    for i in range(12):
        f = [a[0] for a in equations([Jet([I(v)]) for v in X])]
        J = list(zip(*jacobian([I(v) for v in X])))
        det,A = adjugate(J)
        require(det>0,"nonsingular predictor")
        if max(v.mag() for v in f) < 10**9:
            return X,det,A
        for j,row in enumerate(A):
            a,b = dot(row,f)
            X[j] -= ((a+b)*S)//(2*det)
    raise ArithmeticError("prediction failed")


def predict(X,det,A,n):
    c = [[v] for v in X]
    for k in range(1,n):
        for i in range(5):
            c[i].append(S if i==4 and k==1 else 0)
        out = equations([Jet(list(map(I,row))) for row in c])
        f = [row[k] for row in out]
        for j,row in enumerate(A):
            a,b = dot(row,f)
            c[j][k] = -((a+b)*S//(2*det))
    return c


def poly(c,r,d=0):
    """Enclose the d-th derivative over |q| <= r/S."""
    val = zero
    for i in range(len(c)-1,d-1,-1):
        z = c[i] if isinstance(c[i],I) else I(c[i])
        val = halo(r)*val + (z if d==0 else i*z if d==1 else i*(i-1)*z)
    return val


def residual(c,r,n,eps,delta):
    """Jets of f(X(q)+eta+q*xi,u+q) for fixed vector offsets."""
    out = []
    for i,row in enumerate(c):
        a = [poly([comb(j,k)*row[j] for j in range(k,len(row))],r)
             for k in range(n+1)]
        if i<4:
            a[0] = a[0]+halo(eps+ceiling(r*delta,S))
            a[1] = a[1]+halo(delta)
        out.append(Jet(a))
    return equations(out)


def norm2(c,r,eps,A,det):
    """Upper bound on det times the matrix infinity norm in Section 11."""
    origin = [I(row[0])+(halo(eps) if i<4 else zero) for i,row in enumerate(c)]
    cols = jacobian(origin)
    base = [[max(abs((det if i==j else 0)-v) for v in dot(row,col))
             for j,col in enumerate(cols)] for i,row in enumerate(A)]
    box = [poly(row,r)+(halo(eps) if i<4 else zero) for i,row in enumerate(c)]
    slope = [poly(row,r,1) for row in c]
    for j in range(4):
        h = S
        def ev(sign):
            jets = [Jet([v,w+(I(sign*h) if i==j else zero),zero])
                    for i,(v,w) in enumerate(zip(box,slope))]
            return [a[2] for a in equations(jets)]
        col = [a-b for a,b in zip(ev(1),ev(-1))]
        for i,row in enumerate(A):
            base[i][j] += ceiling(max(abs(v) for v in dot(row,col))*r,2*h)
    return max(map(sum,base))


def segment(c,r,det,A,eps,n,rule):
    box = [poly(row,r)+(halo(eps) if i<4 else zero) for i,row in enumerate(c)]
    L,z,t,v,p = box
    if not (L.l>0 and L.h<7*S and t.l>0 and t.h<S):
        return False
    if mode==3 or mode==1:
        if v.h>=t.l or (L*(1-v)).h>=7*S:
            return False
        if mode==3:
            beta = z
        else:
            d = root(1-2*p+(1-4*z)*p*p)
            beta = d*root(1+125*(1+p))/(1+p)
        if not (beta.l>2155*S//100 and beta.h<2225*S//100):
            return False
    else:
        if z.l<=1001*S//1000 or z.h>=1009*S//1000 or v.l<=0:
            return False
        if mode==0 and (t.h>=v.l or (L*v).h>=7*S):
            return False
        if mode==2 and v.h>=S:
            return False
    con = norm2(c,r,eps,A,det)
    if con>=det:
        return False
    def error(d,thick,delta):
        whole = residual(c,r,n,thick,delta)
        origin = residual(c,0,n-1,thick,delta)
        vec = [poly(a+[b[-1]],r,d) for a,b in zip(origin,whole)]
        size = max(max(abs(v) for v in dot(row,vec)) for row in A)
        return ceiling(S*size,det-con)
    if error(0,0,0) >= eps:
        return False
    err = error(1,eps,0)
    Lp,zp,tp,vp = [poly(row,r,1)+halo(err) for row in c[:4]]
    if mode==2:
        if tp.h>=0 or vp.l<=0:
            return False
        if p.l>0:
            return Lp.l>0 and zp.h<0
    else:
        if Lp.h>=0 or tp.l<=0 or vp.h>=0:
            return False
        if mode in (1,3) and (Lp*(1-v)-L*vp).h>=0:
            return False
    if mode==3:
        # Test d z / dR after multiplication by 2*(1-R)^3.
        R = (p*p-1)*I(S//125)
        alpha = z/p
        alphaR = (zp-alpha)*I(125*S//2)/p/p
        v = 2*(1+R)-R*(3+alpha*alpha)-R*R*(1-R)*alpha*alphaR
        return v.l>0 if rule=='up' else v.h<0
    if rule=='up':
        return zp.l>0
    if rule=='down':
        return zp.h<0
    err2 = error(2,eps+ceiling(r*err,S),err)
    zpp = poly(c[1],r,2)+halo(err2)
    if mode==2:
        Lpp = poly(c[0],r,2)+halo(err2)
        return Lpp.l>0 and zpp.h<0
    if mode==1:
        if zpp.h>=-13*S//10 or zpp.l<=-17*S//10:
            return False
    elif zpp.l<=S//100 or zpp.h>=2*S//100:
        return False
    return z,zp,zpp


def extrapolate(c,shift):
    def value(row):
        y = 0
        for v in reversed(row):
            y = v+y*shift//S
        return y
    return [value(row) for row in c[:4]]


def check_segment(a,b,r,seed,rule):
    unit = S//10**8
    x = [v*S//100000 for v in seed]
    n,eps = 7,S//10**15
    prev,count,retries,run = None,0,0,0
    start = a
    while a<b:
        r = min(r,(b-a)//2)
        if r<=0:
            raise ArithmeticError(("radius",mode,rule,a))
        p = a+r
        if prev:
            x = extrapolate(prev,p-prev[-1][0])
        X,det,A = newton(x,p)
        c = predict(X,det,A,n)
        if segment(c,r,det,A,eps,n,rule):
            a += 2*r
            prev = c
            count += 1
            run += 1
            if mode==2 and count==1:
                r = S//250
            elif run==20:
                r = (r*5//(4*unit))*unit
                run = 0
        else:
            retries += 1
            run = 0
            r = (r//(2*unit))*unit
    print(f"mode {mode}, {rule}, {I(start,b).show(7)}: "
          f"{count} intervals and {retries} retries",flush=True)


seed1 = [224075,100698,55183,226]
seed0 = [66800,100194,32200,89300]


def turning(u,seed):
    r,eps,n = S//10**23,S//10**29,7
    def verify(p,radius):
        X,det,A = newton([v*S//100000 for v in seed],p)
        c = predict(X,det,A,n)
        result = segment(c,radius,det,A,eps,n,'curve')
        require(result is not False,"turning point enclosure")
        return result
    left,right = verify(u-r,0),verify(u+r,0)
    if mode==1:
        require(left[1].l>0 and right[1].h<0,"peak")
    else:
        require(left[1].h<0 and right[1].l>0,"trough")
    z,_,curv = verify(u,r)
    lower = (1006978418854799872817518648 if mode==1 else
             1001948636672010436545182605)
    ulp = S//10**27
    require(lower*ulp<z.l and z.h<(lower+1)*ulp,"printed value bounds")
    if mode==1:
        b = 3972279767970653527495047938
        coeff = 4*one/z
        require(b*ulp<coeff.l and coeff.h<(b+1)*ulp,"printed coefficient")
    print("turning point in",I(u-r,u+r).show(24))
    print("value in",z.show(27))
    print("coefficient in",(4*one/z).show(27))
    print("curvature in",curv.show(17),flush=True)


def check():
    global mode
    mode = 3
    check_segment(S,249*S//100,S//1000,[397150,2198274,37200,5930],'up')
    check_segment(259*S//100,27*S//10,S//500,[220000,2199000,55900,1],'down')
    mode = 1
    check_segment(-9583992*S//10**7,-9543352*S//10**7,S//25000,seed1,'curve')
    turning(-956319740241981069421116*S//10**24,seed1)
    mode = 0
    check_segment(-95*S//100,-425*S//1000,S//2000,[121977,100695,766,175970],'down')
    check_segment(-425*S//1000,-415*S//1000,S//2000,seed0,'curve')
    turning(-419563621371119562080384*S//10**24,seed0)
    check_segment(-415*S//1000,3*S//10,S//500,seed0,'up')
    mode = 2
    check_segment(0,4*S//10,S//10**5,[58214,100440,60827,60827],'even')


if __name__=="__main__":
    check()
