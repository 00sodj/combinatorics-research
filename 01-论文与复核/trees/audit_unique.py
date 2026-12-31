"""Independent verification by direct distance entries and nested interpolation.

This file does not import the main certificate. The polynomial degrees are
bounded directly from the moment expressions in the manuscript. Only
actual spiders (m=9..15, r=0..8, h=1..11) are used as interpolation nodes.
"""
from fractions import Fraction as R
from functools import lru_cache
from itertools import product


def check(test, *where):
    if not test:
        raise ArithmeticError(where)


def mult(x,y):
    a,b=x
    c,d=y
    return a*c+b*d/3,a*d+b*c


@lru_cache(None)
def sample(m,r,h):
    N=m*h+r
    n=N+1
    d=[0]+[1+j//m for j in range(N)]
    arms=[-1]+[j%m for j in range(N)]
    # f_i = (a_i + b*c)/(4mN). Use c^2 = 1/3.
    b=4*m*N+3*m*m
    av=[4*m*m*x+2*N for x in d]
    U=C0=C1=X0=X1=Y0=Y1=0
    for i,(u,arm) in enumerate(zip(d,arms)):
        row=[u+v if arm!=ar else abs(u-v) for v,ar in zip(d,arms)]
        x=av[i]
        y=sum(t*z for t,z in zip(row,av))
        s=sum(row)
        w=s*b
        U+=s
        C0+=3*x*x+b*b
        C1+=2*x*b
        X0+=3*x*y+b*w
        X1+=x*w+b*y
        Y0+=3*y*y+w*w
        Y1+=2*w*y
    C=R(C0,3),C1
    X=R(X0,3),X1
    Y=R(Y0,3),Y1
    s,t=R(1,m),R(m,N)
    P=R(1,2)-s/10
    Q=1-t/4+s/15
    upper=P+t*t/5+t*s/2-s*s/100,Q
    lower=P+t*t/10+2*t*s/5-3*s*s/100,Q
    Ux=mult(upper,X)
    Lc=mult(lower,C)
    return (tuple((n*x-U*c)*R(1,16*m*N**6) for x,c in zip(X,Lc)),
            tuple((U*x-n*y)*R(1,16*N**8) for x,y in zip(Ux,Y)))


@lru_cache(None)
def basis(grid,lo,hi):
    # Homogenize the Lagrange basis itself, without constructing any
    # global monomial coefficients or using the binomial transform.
    rows=[]
    for xi in grid:
        p=[R(1)]
        for xj in grid:
            if xj==xi:
                continue
            p=[((lo-xj)*v+(hi-xj)*u)/(xi-xj) for u,v in zip([0]+p,p+[0])]
        rows.append(p)
    return tuple(zip(*rows))


def convert(nodes,values,lo,hi):
    return [tuple(sum(x*y for x,y in zip(column,v)) for v in zip(*values))
            for column in basis(tuple(nodes),lo,hi)]


def interpolation(upper):
    sdeg,tdeg,wdeg=(6,10,8) if upper else (6,8,6)
    smax,tmax=(R(1,2),R(1,11)) if upper else (R(1,10),R(1,20))
    ms=list(range(9,9+sdeg+1))
    rs=list(range(wdeg+1))
    hs=list(range(1,tdeg+2))
    partial={}
    for m in ms:
        for r in rs:
            ts=[R(m,m*h+r) for h in hs]
            values=[sample(m,r,h)[upper] for h in hs]
            partial[m,r]=convert(ts,values,R(0),tmax)
    for half in (0,1):
        count=0
        for t in range(tdeg+1):
            theta_rows={}
            for m in ms:
                ws=[R(r,m) for r in rs]
                v=[partial[m,r][t] for r in rs]
                theta_rows[m]=convert(ws,v,R(half,2),R(half+1,2))
            for r in rs:
                sgrid=[R(1,m) for m in ms]
                v=[theta_rows[m][r] for m in ms]
                for i,(a,b) in enumerate(convert(sgrid,v,R(0),smax)):
                    if i+t<2:
                        check(a==b==0,upper,half,i,t,r,a,b)
                    else:
                        # For a+b/sqrt(3)>0 compare squares if needed.
                        good=(a>=0 and b>=0 and a+b>0 or
                              a>0 and 3*a*a>b*b or
                              b>0 and b*b>3*a*a)
                        check(good,upper,half,i,t,r,a,b)
                        count+=1
        print('Lagrange interpolation:',('lower','upper')[upper],half,count,flush=True)


def ratios(n,m,steps):
    # Use the identity d(u,v)=d(u)+d(v)-2min(d(u),d(v)) on a common arm.
    # Within-arm terms below are evaluated by two prefix sums, independently
    # of the matrix recurrence used in the principal file.
    h,r=divmod(n-1,m)
    blocks=[(m-r,[1]*h)]
    if r:blocks.append((r,[1]*(h+1)))
    root=1
    for power in range(steps+1):
        S=root+sum(k*sum(x) for k,x in blocks)
        newroot=sum(k*sum(j*t for j,t in enumerate(x,1)) for k,x in blocks)
        up=lo=newroot,root
        result=[]
        for k,x in blocks:
            tail=sum(x)
            past=0
            y=[]
            for i,u in enumerate(x,1):
                tail-=u
                past+=i*u
                z=newroot+i*S-2*(past+i*tail)
                y.append(z)
                if power==steps:
                    if z*up[1]>u*up[0]:up=z,u
                    if z*lo[1]<u*lo[0]:lo=z,u
            result.append((k,y))
        root,blocks=newroot,result
        if power==0:
            total=root+sum(k*sum(x) for k,x in blocks)
    return R(n*lo[0],total*lo[1]),R(n*up[0],total*up[1])


def finite():
    count=refined=0
    for n in range(300,901):
        mm=[m for m in range(2,n) if 11*m<n-1]
        quotients={m:ratios(n,m,8) for m in mm}
        count+=len(mm)
        low=max(v[0] for v in quotients.values())
        possible=[m for m in mm if quotients[m][1]>=low]
        refined+=len(possible)
        bounds={m:ratios(n,m,30) for m in possible}
        win=max(bounds,key=lambda m:bounds[m][0])
        check(bounds[win][0]>=low,n,win)
        check(all(v[1]<bounds[win][0] for m,v in bounds.items() if m!=win),n,win)
    print('Independent Collatz checks:',count,refined)


if __name__=='__main__':
    interpolation(0)
    interpolation(1)
    finite()
