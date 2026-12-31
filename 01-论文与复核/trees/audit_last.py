"""Private independent stress test. Imports the previous interpolation utility only."""
from fractions import Fraction as R
from functools import lru_cache
from math import lcm, isqrt
from itertools import groupby
from audit_unique import check, ratios, convert, mult

Q = lcm(2, 4, 10, 15, 32, 60, 1050, 225, 4725, 6, 2100, 5, 160, 128, 8, 20, 25)
def positive(a,b):
    return ((a>=0 and b>=0 and a+b>0) or (a>0 and 3*a*a>b*b)
            or (b>0 and b*b>3*a*a))

@lru_cache(None)
def terms(m,r):
    z=r*(m-r)
    a0=Q*m**4//2-Q*m**3//10-73*Q*m**2//1050-41*Q*m//1050
    a1=Q*m**4//10-Q*m**3//6
    a2=-Q*m**5//5-14*Q*z*m**3//5
    b0=Q*m**4+Q*m**3//15+19*Q*m**2//225+311*Q*m//4725
    b1=-Q*m**5//4+37*Q*m**4//60-493*Q*m**3//2100
    b2=7*Q*m**6//32+Q*z*m**4//2-23*Q*m**5//160+13*Q*z*m**3//6
    b3=-25*Q*m**7//128-Q*z*m**4*(8*r+m)//8
    return (a0,a1,a2,b0,b1,b2,b3)

def enclose(N,m):
    # Numerators over Q*m^4*N^4, computed without building any polynomial arrays.
    a0,a1,a2,b0,b1,b2,b3=terms(m,N%m)
    a=((a0*N+a1)*N+a2)*N*N
    b=(((b0*N+b1)*N+b2)*N+b3)*N
    return (a-Q*N**3*(2*N+11*m*m)//20,
            a+Q*N**4//25+Q*m*m*N**3//10+6*Q*m**8//5,
            b,Q*m**4*N**4)

@lru_cache(None)
def sample(m,r,h):
    N=m*h+r
    n=N+1
    d=60*m*N**3
    # Trial vector (a+b*c)/d, common on each depth.
    def trial(j):
        p=m*j
        a=60*m*N*N*p-16*N**3+240*N*p*p-120*p**3
        b=d+45*m*m*N*N+144*N**3-360*N*p*p+240*p**3
        return a,b
    vertices=[(0,0,1,trial(0))]+[(i,j,w,trial(j))
             for i,w in ((1,m-r),(2,r)) if w for j in range(1,h+i)]
    V=Z0=Z1=X0=X1=Y0=Y1=0
    for i,j,w,(a,b) in vertices:
        x=y=0
        for u,v,p,(k,l) in vertices:
            # Distances from any one of w vertices to all p targets.
            weight=(p-1)*(j+v)+abs(j-v) if i==u else p*(j+v)
            V+=w*weight
            x+=weight*k
            y+=weight*l
        Z0+=w*(3*a*a+b*b)
        Z1+=w*2*a*b
        X0+=w*(3*a*x+b*y)
        X1+=w*(a*y+b*x)
        Y0+=w*(3*x*x+y*y)
        Y1+=w*2*x*y
    z,x,y=(R(Z0,3),Z1),(R(X0,3),X1),(R(Y0,3),Y1)
    lo,hi,b,den=enclose(N,m)
    lz=mult(z,(R(lo,den),R(b,den)))
    ux=mult(x,(R(hi,den),R(b,den)))
    return (tuple((n*e-V*f)*R(m,N**4*d*d) for e,f in zip(x,lz)),
            tuple((V*e-n*f)*R(m*m,N**6*d*d) for e,f in zip(ux,y)))

def interpolation(upper):
    ds,dg,dt=(20,16,15) if upper else (17,13,13)
    ms=list(range(16,16+ds+1))
    rs=list(range(dt+1))
    hs=list(range(1,dg+2))
    partial={}
    for m in ms:
        for r in rs:
            gs=[R(m*m,m*h+r) for h in hs]
            values=[sample(m,r,h)[upper] for h in hs]
            partial[m,r]=convert(gs,values,R(1,5),R(9,10))
    print("Initial interpolation complete.",upper,flush=True)
    for half in (0,1):
        count=0
        for g in range(dg+1):
            theta_rows={}
            for m in ms:
                ws=[R(r,m) for r in rs]
                v=[partial[m,r][g] for r in rs]
                theta_rows[m]=convert(ws,v,R(half,2),R(half+1,2))
            for r in rs:
                sgrid=[R(1,m) for m in ms]
                v=[theta_rows[m][r] for m in ms]
                for i,(a,b) in enumerate(convert(sgrid,v,R(0),R(1,26))):
                    if i<4:
                        check(a==b==0,upper,half,i,g,r,a,b)
                    else:
                        check(positive(a,b),upper,half,i,g,r,a,b)
                        count+=1
        print('Independent interpolation:',('lower','upper')[upper],half,count,flush=True)

def early():
    prev=(R(1),R(1))
    drops=[]
    changed=0
    arm=0
    for n in range(3,3148):
        N=n-1
        # Use all arm counts up to 899 edges. Thereafter, widen the strict window.
        if n<300:
            ms=list(range(2,n))
        elif n<=900:
            ms=[x for x in range(2,n) if 11*x<N]
        else:
            ms=[x for x in range(2,isqrt(N)+1) if 22*N<=100*x*x<=85*N]
        pairs={m:ratios(n,m,8) for m in ms}
        best=max(v[0] for v in pairs.values())
        finals={m:ratios(n,m,28) for m,(x,y) in pairs.items() if y>=best}
        win=max(finals,key=lambda m:finals[m][0])
        lo,hi=finals[win]
        check(lo>=best and all(m==win or y<lo for m,(x,y) in finals.items()),n)
        if hi<prev[0]:
            drops.append(n-1)
            changed+=int(win!=arm)
        else:check(lo>prev[1],n)
        if n in (3146,3147):
            print(n,win,(1-1/lo)*10**20//1,(1-1/hi)*10**20//1,flush=True)
        arm=win
        prev=(lo,hi)
    runs=[list(v for i,v in g) for j,g in groupby(enumerate(drops),key=lambda z:z[1]-z[0])]
    print("Earlier cases:",len(drops),changed,len(runs),flush=True)
    from pathlib import Path
    tx=Path("last-decrease.tex").read_text(encoding="utf-8-sig")
    table=tx.split(r"\begin{tabular}{rrrrrrrr}")[1].split(r"\end{tabular}")[0]
    expected=[p.replace("--","-") for p in table.replace("&"," ").replace(r"\hline","").replace(chr(92)," ").split()]
    check(expected==[str(x[0]) if len(x)==1 else f"{x[0]}-{x[-1]}" for x in runs])
    print("All 104 table cells match.",flush=True)

def above(x,y):
    a,b,d=x
    k,l,z=y
    return positive(a*z-k*d,b*z-l*d)

def later():
    def scan(N):
        rows=[]
        best=(0,0,1)
        win=0
        # Deliberately use a larger set than the proof's necessary window.
        for m in range(26,isqrt(N)+1):
            if 22*N<=100*m*m<=85*N:
                lo,hi,b,d=enclose(N,m)
                if above((lo,b,d),best):
                    best=(lo,b,d)
                    win=m
                if m<110:
                    rows.append((m,(hi,b,d)))
        check(win>0)
        return best,win,[(m,x) for m,x in rows if not above(best,x)]
    current=scan(3146)
    total=refined=0
    for N in range(3146,54006):
        rows=current[2]
        current=scan(N+1)
        total+=len(rows)
        for m,x in rows:
            if not above(current[0],x):
                refined+=1
                check(ratios(N+1,m,22)[1]<ratios(N+2,current[1],22)[0],N,m)
    print("Later cases, widened window:",total,refined,flush=True)

if __name__=="__main__":
    interpolation(0)
    interpolation(1)
    early()
    later()
