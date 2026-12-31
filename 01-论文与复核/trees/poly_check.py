"""Independent check using the actual proportion p at level g.

This version never constructs or clips a polygon. The variables are
(H,X,p) where X = H-J. A closed region is a box cut by three planes.
Enumerate its extreme points and check a separate affine bound at each
one, at both endpoints of the interval in a = 1/n.
"""

from fractions import Fraction as R
from itertools import combinations
from functools import lru_cache


def check(value, *details):
    if not value:
        raise ArithmeticError(details)


def det(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))


def vertices(box, C, U):
    # Each halfspace has the form aH+bX+cp <= d.
    inequalities=[(-1,1,1,0),(C.denominator,-C.denominator,-C.numerator,0),
                  (0,-U.denominator,-U.numerator,-U.numerator)]
    for i,(lower,upper) in enumerate(box):
        for sign,point in ((-1,lower),(1,upper)):
            coeff=[0,0,0,sign*point.numerator]
            coeff[i]=sign*point.denominator
            inequalities.append(tuple(coeff))
    data=set()
    for lines in combinations(inequalities,3):
        x,y,z,b=zip(*lines)
        m=det(x,y,z)
        if not m:continue
        u,v,w=det(b,y,z),det(x,b,z),det(x,y,b)
        if m<0:u,v,w,m=-u,-v,-w,-m
        if all(i*u+j*v+k*w<=r*m for i,j,k,r in inequalities):
            data.add((R(u,m),R(v,m),R(w,m)))
    return tuple(sorted(data))


@lru_cache(None)
def stats(g,h,e,point):
    H,X,p=point
    J=H-X
    w=[(J-p)*R(2**j,2**(g-1)-1) for j in range(g-1)]+[p]+[1]*e+[X-e]
    s1=sum(range(1,h+1))+(H-h)*(h+1)
    s2=sum(j*j for j in range(1,h+1))+(H-h)*(h+1)**2
    t=sum(j*x for j,x in enumerate(w,1))
    check(0<=min(w)<=max(w)<=1 and sum(w)==H and t>=s1,g,h,e,point)
    return w,s1,s2,t


def test(g,h,e,point,z,r,amax,c):
    H,X,p=point
    ell=g+e
    w,s1,s2,t=stats(g,h,e,point)
    check(0<r and z<=1+ell*(1-2*amax))
    for a in (R(0),amax):
        P=(1-a)*(s1+t)-2*a*(s2+(h+1)*(t-s1))
        V=sum(x*(j-a*j*(2*ell+1-j)-z)**2 for j,x in enumerate(w,1))
        Q=H*(R(1,4)+a*R(7,4)+a*z*z)+(1-a)*(V-w[0]/4)
        if c*r*(2*P-H*r)<=Q:
            return False
    return True


def prove(g,h,e,C,U,box,c,n0,depth=0):
    points=vertices(box,C,U)
    if not points:return 0,0,0
    centre=tuple(sum(v)/len(v) for v in zip(*points))
    H,X,p=centre
    w,s1,s2,t=stats(g,h,e,centre)
    ell=g+e
    a=R(1,2*n0)
    z=(1-a)*sum(x*(j-a*j*(2*ell+1-j)) for j,x in enumerate(w,1))/H
    r=((1-a)*(s1+t)-2*a*(s2+(h+1)*(t-s1)))/H
    if g>=2:z=max(z,g-R(1,2),R(5,3))
    z=min(z,1+ell*(1-4*a))
    if all(test(g,h,e,v,z,r,2*a,c) for v in points):
        return 1,depth,len(points)
    check(depth<25,"bad",g,h,e,box)
    widths=[max(v)-min(v) for v in zip(*points)]
    i=widths.index(max(widths))
    col=[v[i] for v in points]
    mid=(min(col)+max(col))/2
    left,right=box.copy(),box.copy()
    left[i]=(box[i][0],mid)
    right[i]=(mid,box[i][1])
    x,x1,x2=prove(g,h,e,C,U,left,c,n0,depth+1)
    y,y1,y2=prove(g,h,e,C,U,right,c,n0,depth+1)
    return x+y,max(x1,y1),x2+y2


def audit():
    rows=[(125,R(50,47))]*4+[(150,R(133,125)),(175,R(213,200)),
         (200,R(533,500)),(230,R(2133,2000)),(255,R(1067,1000)),(300,R(427,400))]
    totals=[0,0,0]
    for g in range(1,30):
        cells=leaves=top=size=0
        for h,(n0,F0) in enumerate(rows,1):
            n0=max(n0,3*2**(g-1))
            for e in range(max(0,h-2),h+1):
                for t in ((2,3,4) if h==1 and g in (2,3) else (0,)):
                    C=2-R(1,2**(g-1)) if not t else 1+(2-R(1,2**(g-2)))/t
                    U=R(t,t-1) if t in (2,3) else R(1)
                    box=[(R(h),R(h+1)),(R(e),R(e+1)),(R(0),R(1))]
                    x,y,z=prove(g,h,e,C,U,box,F0*(F0-1),n0)
                    cells+=int(x>0)
                    leaves+=x
                    top=max(top,y)
                    size+=z
        totals=[a+b for a,b in zip(totals,(cells,leaves,size))]
        print(g,cells,leaves,top,size,flush=True)
    print("total",*totals)


if __name__=="__main__":audit()
