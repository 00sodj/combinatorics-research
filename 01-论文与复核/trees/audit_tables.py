"""Numerical and tabular cross-checks for the final internal audit."""
from pathlib import Path
from fractions import Fraction as R
import re
from audit_unique import ratios


def check(ok,*args):
    if not ok:
        raise ArithmeticError(args)


def read(name):
    b=Path(name).read_bytes()
    return b.decode("utf-16" if b.startswith(b"\xff\xfe") else "utf-8-sig")


def quotient(n,m,u,v):
    # Matrix entries are computed from the two possible relations of
    # a pair of vertices, belonging to the same arm or to different arms.
    h,r=divmod(n-1,m)
    vs=[(0,0,1)]+[(t,j,w) for t,w in ((1,m-r),(2,r)) if w
                   for j in range(1,h+t)]
    rows=[[(i+j)*w-(2*min(i,j) if t==p else 0)
           for p,j,w in vs] for t,i,_ in vs]
    def dot(x,y):
        return sum(w*a*b for (_,_,w),a,b in zip(vs,x,y))
    def matvec(x):
        return [sum(a*b for a,b in zip(row,x)) for row in rows]
    one=[1]*len(vs)
    row_sums=matvec(one)
    x=matvec(row_sums)
    y=matvec(x)
    return v*n*dot(x,y)-u*dot(one,row_sums)*dot(x,x)


def witnesses():
    tex=read("spider-all.tex")
    records=re.findall(r"(?m)^(\d+) & (\d+) & \$(\d+)/(\d+)\$ & (\d+) & \$(\d+)\$",tex)
    check(len(records)==7)
    for record in records:
        n0,m,u,v,h,claimed=map(int,record)
        coeff=[]
        for i in range(m):
            row=[quotient(n0+i+m*j,m,u,v) for j in range(14)]
            for _ in range(13):
                coeff.append(row[0])
                row=[b-a for a,b in zip(row,row[1:])]
            check(row==[0])
        check(min(coeff)==claimed>0,n0)
        print("Witness",n0,m,h,len(coeff),claimed)


def bounds():
    # Exactly enclose the irrational constants, without algebraic-number classes.
    lo,hi=R(577350269189625,10**15),R(577350269189626,10**15)
    check(3*lo**2<1<3*hi**2)
    p,q=R(47,100),R(92,100)
    for c in (lo,hi):
        a,b=c/4,R(1,10)-c/15
        for x in (R(65,100),R(69,100)):
            check(a*x+b/x<R(189,1000))
            check(x*x/10+R(2,5)-R(3,100*x*x)>R(37,100))
        for x,delta in ((p,R(16,100)),(q,R(3,100))):
            loss=a*x+b/x-R(189,1000)
            check(loss>0)
            check(30*loss-(x*x/5+R(1,2)-R(1,100)/x**2)+R(37,100)>delta)
        check(a-b/p**2<0<a-b/q**2-R(2,55)-R(1,1500)/q**3)
    for m,H,g,L,E,W,bound in ((4,42,3,"1.25","1.16","0.24","3.03"),
             (8,15,4,"1.1","0.25","0.54","1.54"),
             (20,11,5,"1.04","0.077","0.79","1.22")):
        L,E,W,bound=map(R,(L,E,W,bound))
        u=R(47,100)
        d=R(1,2)-R(H+1,m*H)
        check(W<=2*d*d*m/(1+m*d))
        check(E>=R(H+3,m*H-3*H-3))
        factor=R(99,100)-R(81,100*m)-R(228,100*g*(H+1))
        check(L*factor*R(427,400)>1)
        check(L*(1+E)+u/m+u*u/(4*L*W)+L*L/(300*W)<bound<R(H-1,8))
    print("Window constants and three long-arm table rows verified.")


def table_checks():
    small=[list(map(int,z.split())) for z in read("audit_small.log").splitlines() if z[0].isdigit()]
    base=[z.split() for z in read("check_minimal.log").splitlines()[1:124]]
    check(len(small)==len(base)==123)
    for (n,m,v,r,c),row in zip(small,base):
        check((n,m,c+n-2)==(int(row[0]),int(row[1]),int(row[3])))
    try:
        tex=read("spider-all.tex").split("The unique winning arm counts are as follows.")[1].split(r"\end{tabular}")[0]
    except IndexError:
        raise ValueError("missing table")
    table={}
    for row in tex.splitlines():
        if not re.match(r"^\d|^&",row):
            continue
        data=row.replace("\\","").split("&")
        check(len(data)==6,row)
        for interval,value in zip(data[::2],data[1::2]):
            if not interval.strip():
                continue
            vals=list(map(int,interval.split("--")))
            for i in range(vals[0],vals[-1]+1):
                check(i not in table)
                table[i]=int(value)
    check(set(table)==set(range(125,300)))
    for n,m in table.items():
        opts={j:ratios(n,j,18) for j in range(2,n)}
        check(all(j==m or opts[j][1]<opts[m][0] for j in opts),n,m)
    print("Small-order log and 175 middle-order table entries independently verified.")
    examples=re.findall(r"(?m)^(\d+)&(\d+)&\$(\d+)\$&\$(\d+)\$",read("transitions.tex"))
    check(len(examples)==4)
    for entry in examples:
        n,m,a,b=map(int,entry)
        opts={j:ratios(n,j,28) for j in range(2,n) if 11*j<n-1}
        check(all(j==m or opts[j][1]<opts[m][0] for j in opts),n,m)
        check(a<10**14*(1-1/opts[m][0])<=10**14*(1-1/opts[m][1])<b)
    print("All four transition examples independently verified.")


if __name__=="__main__":
    witnesses()
    bounds()
    table_checks()
