"""Integer certificate for the two sharp information inequalities.

Python 3.9 or later, standard library only. I(l,h) represents [l/S,h/S].
No floating-point arithmetic is used for branching, enclosures or output.
"""
from fractions import Fraction
from functools import lru_cache
from math import factorial

S = 10**42


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


class I:
    """Intervals on a fixed rational grid."""
    __slots__ = "l", "h"

    def __init__(self, l, h=None):
        self.l = l
        self.h = l if h is None else h
        require(type(self.l) is int and type(self.h) is int and self.l <= self.h,
                "interval initialization")

    def __add__(self, t):
        if type(t) is int:
            return I(self.l+S*t, self.h+S*t)
        return I(self.l+t.l, self.h+t.h)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.h, -self.l)

    def __sub__(self, t):
        return self+(-t)

    def __rsub__(self, t):
        return (-self)+t

    def __mul__(self, t):
        if type(t) is int:
            return I(self.l*t, self.h*t) if t >= 0 else I(self.h*t, self.l*t)
        prod = self.l*t.l, self.l*t.h, self.h*t.l, self.h*t.h
        return I(min(prod)//S, -((-max(prod))//S))

    __rmul__ = __mul__

    def __truediv__(self, t):
        require(t.l > 0, "positive denominator")
        if self.l >= 0:
            return I((self.l*S)//t.h, -((-self.h*S)//t.l))
        if self.h <= 0:
            return I((self.l*S)//t.l, -((-self.h*S)//t.h))
        return I((self.l*S)//t.l, -((-self.h*S)//t.l))

    def mid(self):
        return (self.l+self.h)//2

    def rad(self):
        return self.h-self.mid()

    def mag(self):
        return max(abs(self.l),abs(self.h))

    def square(self):
        lo = 0 if self.l <= 0 <= self.h else min(self.l**2,self.h**2)//S
        return I(lo,-((-self.mag()**2)//S))

    def show(self, digits=25):
        scale = 10**digits
        def fmt(u):
            sign = "-" if u < 0 else ""
            return f"{sign}{abs(u)//scale}.{abs(u)%scale:0{digits}}"
        return (fmt(self.l*scale//S),fmt(-((-self.h*scale)//S)))


@lru_cache(maxsize=16000)
def exp_at(v):
    """Enclose exp(v/S) using Taylor degree 32 at v/(8*S), then square."""
    require(abs(v) <= 4*S, "bounded exponential argument")
    a = b = S
    for k in range(32,0,-1):
        if v < 0:
            a,b = b,a
        den = 8*k*S
        a,b = S+(v*a)//den, S-((-v*b)//den)
    a -= 1
    b += 1
    require(a > 0, "positive exponential")
    for _ in range(3):
        a,b = a*a//S, -((-b*b)//S)
    return a,b


def exponential(u):
    return I(exp_at(u.l)[0],exp_at(u.h)[1])


@lru_cache(maxsize=16000)
def moments_at(v):
    """Enclose E(z)=integral exp(tz)dt and E'(z)=integral t exp(tz)dt on [0,1]."""
    if not v:
        return S,S,S//2,S//2
    a,b = exp_at(v)
    if abs(v) < S//10**10:
        # Pointwise bounds min(1,e^z) <= exp(tz) <= max(1,e^z).
        a,b=min(a,S),max(b,S)
        return a,b,a//2,-((-b)//2)
    lo,hi = (a,b) if v>0 else (b,a)
    e1 = (lo-S)*S//v
    e2 = -((-(hi-S)*S)//v)
    t1,t2 = (a,b) if v>=S else (b,a)
    d1 = ((v-S)*t1+S*S)*S//(v*v)
    d2 = -((-((v-S)*t2+S*S)*S)//(v*v))
    return e1,e2,d1,d2


def moment(u, order):
    # Both moments increase in the argument.
    k = 2*order
    return I(moments_at(u.l)[k],moments_at(u.h)[k+1])


def evaluate(box,n,m,derivative):
    """Residuals at a point, or a full interval Jacobian over the box."""
    L,g = box[:2]
    free = [j for j in range(n) if j not in (0,m)]
    y = [I(0)]*n
    y[m] = I(S)
    for j,z in zip(free,box[2:]):
        y[j] = z
    h = [y[(j+1)%n]-v for j,v in enumerate(y)]
    w = [exponential(-L*v) for v in y]
    W = sum(w)
    mu = sum(v*t for v,t in zip(w,y))/W
    u = [mu-v for v in y]
    B = [h[i]-h[i-1]*moment(L*h[i-1],0) for i in range(n)]
    if not derivative:
        return [(2+L*z)*z-g*b for z,b in zip(u,B)]
    p = [v/W for v in w]
    muL = -sum(v*q.square() for v,q in zip(p,u))
    J = []
    for i,v in enumerate(u):
        a = h[i-1]
        t = L*a
        k = 2+2*L*v
        row = [v.square()+k*muL+g*a.square()*moment(t,1),-B[i]]
        for j in free:
            uji = p[j]*(1+L*u[j])-int(i==j)
            Bji = (int(j==(i+1)%n)-int(i==j)
                   -exponential(t)*(int(i==j)-int(j==(i-1)%n)))
            row.append(k*uji-g*Bji)
        J.append(row)
    return J


def minor_det(a):
    if len(a)==2:
        return a[0][0]*a[1][1]-a[0][1]*a[1][0]
    (a,b,c),(d,e,f),(g,h,i)=a
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def adjugate(J):
    """An integer preconditioner. No approximation in the inverse is needed."""
    H = [[u.mid() for u in row] for row in J]
    n = len(H)
    A = [[(-1)**(i+j)*minor_det([row[:i]+row[i+1:] for row in H[:j]+H[j+1:]])
          for j in range(n)] for i in range(n)]
    det = sum(H[0][i]*A[i][0] for i in range(n))
    if det < 0:
        return -det,[[-u for u in row] for row in A]
    return det,A


def dot(row, intervals):
    low=high=0
    for t,v in zip(row,intervals):
        if t >= 0:
            low += t*v.l
            high += t*v.h
        else:
            low += t*v.h
            high += t*v.l
    return low,high


def contract(box,n,m):
    """Apply the interval mean-value identity with a rational preconditioner."""
    c = [v.mid() for v in box]
    r = [v.rad() for v in box]
    F = evaluate([I(z) for z in c],n,m,False)
    J = evaluate(box,n,m,True)
    for f,row in zip(F,J):
        distance = max(0,f.l,-f.h)
        if distance*S > sum(v.mag()*s for v,s in zip(row,r)):
            return None,False
    det,A = adjugate(J)
    if det == 0:
        return box,False
    columns = list(zip(*J))
    unique = True
    new = []
    # K=S*A/det. A root X must satisfy
    # X=c-K*F(c)+(Id-K*[J])*(X-c).
    for i,row in enumerate(A):
        low,high = dot(row,F)
        width = norm = 0
        for j,col in enumerate(columns):
            a,b = dot(row,col)
            center = det if i==j else 0
            bound = max(abs(center-a),abs(center-b))
            width += bound*r[j]
            norm += bound
        if norm >= det:
            unique = False
        lo = max(box[i].l,c[i]-(S*high+width+det-1)//det)
        hi = min(box[i].h,c[i]-(S*low-width)//det)
        if lo > hi:
            return None,False
        new.append(I(lo,hi))
    return new,unique


def search(n,m):
    low,high = (700,8000) if n==3 else (1002,16000)
    start = [I(0,34*S//10),I(low*S//1000,high*S//1000)]+[I(0,S)]*(n-2)
    stack = [(start,0)]
    survivors = []
    count=0
    while stack:
        box,depth = stack.pop()
        count+=1
        require(depth < 85,"unresolved box")
        new,unique = contract(box,n,m)
        if new is None:
            continue
        if unique and max(v.rad() for v in new) < S//10**30:
            survivors.append(new)
            continue
        def size(vals):
            return [v.rad()*(2 if i==0 else 5) for i,v in enumerate(vals)]
        sizes = size(new)
        if 3*max(sizes) <= 2*max(size(box)):
            stack.append((new,depth+1))
            continue
        k = sizes.index(max(sizes))
        v = new[k]
        a,b = new[:],new[:]
        a[k]=I(v.l,v.mid())
        b[k]=I(v.mid(),v.h)
        stack.extend([(a,depth+1),(b,depth+1)])
    print(f"n={n}, least coordinate position={m+1}, {count} boxes, "
          f"{len(survivors)} surviving",flush=True)
    if not survivors:
        return None
    hull = [I(min(v.l for v in vs),max(v.h for v in vs)) for vs in zip(*survivors)]
    new,unique = contract(hull,n,m)
    require(unique and new is not None,"one root in the surviving hull")
    print("Gamma",*new[1].show(28),flush=True)
    print("L",*new[0].show(28),flush=True)
    for y in new[2:]:
        print("y",*y.show(28),flush=True)
    return new


def witness(x, minimum):
    """Prove W/K > minimum using logarithms relative to the smallest entry."""
    base = min(x)
    def log_ratio(t):
        z = Fraction(t-base,t+base)
        require(0 <= z <= Fraction(1,3), "logarithm argument")
        a = sum(2*z**(2*j+1)/(2*j+1) for j in range(60))
        b = a+2*z**121/(121*(1-z*z))
        return I(a*S//1,-((-b*S)//1))
    y = [log_ratio(t) for t in x]
    W = sum(t*z.square() for t,z in zip(x,y))*sum(x)
    W -= sum(t*z for t,z in zip(x,y)).square()
    K = sum(t*(z-y[(i+1)%len(x)]) for i,(t,z) in enumerate(zip(x,y)))
    K *= sum(x)
    require(K.l > 0 and W.l*1000 > minimum*K.h,"strict test ratio")


def cubic(box):
    """Coefficient Gamma*Cov_P(log P,log(P_i/P_{i+1}))/K(P)."""
    L,g,y1 = box[:3]
    y = [I(0),y1,I(S)]+box[3:]
    w = [exponential(-L*v) for v in y]
    mu = sum(v*t for v,t in zip(w,y))/sum(w)
    h = [y[(j+1)%len(y)]-v for j,v in enumerate(y)]
    K = sum(t*b for t,b in zip(w,h))
    C = sum(t*b*(mu-v) for t,b,v in zip(w,h,y))
    return g*L*C/K


def verify():
    require(2*S < 2**33*factorial(33),"exponential tail")
    require(exp_at(14*S//10)[0] > 4*S,"log 4 < 1.4")
    witness([10,6,5],700)
    witness([13,10,7,8],1002)
    def strict_digits(v, lower, digits):
        require(lower*S < v.l*10**digits <= v.h*10**digits < (lower+1)*S,
                "strict decimal bounds")
    for n in (3,4):
        results=[search(n,m) for m in range(1,n)]
        require(sum(x is not None for x in results)==1,"unique extremal type")
        require(results[1] is not None,"third coordinate is minimal")
        gamma = results[1][1]
        beta = cubic(results[1])
        strict_digits(gamma, (7082965876357849475177134593,
                              10028809672762913941225344823)[n-3],28)
        strict_digits(beta, (70520868154458676623966295,
                             100671502807179344689800815)[n-3],26)
        print("Cubic",*beta.show(26),flush=True)


if __name__=="__main__":
    verify()
