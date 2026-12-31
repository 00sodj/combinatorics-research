"""Independent certificate for the short-arm region of spider-all.tex.

This program recomputes polygons as the convex hull of all feasible pairwise
intersections. No clipping routine is used. Every mixed polynomial is tested
by interpolating (1+t)^4 b(t/((1+t)n_*)) at t=0,1,2,3,4. Strictly positive
power coefficients give the desired sign, including both endpoints.
Only Python's standard library is required.
"""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb

# h maps to the first row including h+1.
def threshold(h):
    for hmax, n, f in [(5,125,Q(50,47)),(6,150,Q(133,125)),(7,175,Q(213,200)),
                        (8,200,Q(533,500)),(9,230,Q(2133,2000)),
                        (10,255,Q(1067,1000)),(11,300,Q(427,400))]:
        if h < hmax:
            return n, f*(f-1)
    raise ValueError(h)


def orient(o,u,v):
    return (u[0]-o[0])*(v[1]-o[1])-(u[1]-o[1])*(v[0]-o[0])


def hull(lines):
    # A line (a,b,c) means a H + b J + c >= 0.
    pts=set()
    for (a,b,c),(d,e,f) in combinations(lines,2):
        det=a*e-b*d
        if det == 0:
            continue
        H=Q(b*f-e*c)/det
        J=Q(c*d-a*f)/det
        if all(x*H+y*J+z >= 0 for x,y,z in lines):
            pts.add((H,J))
    if len(pts)<3:
        return sorted(pts)
    out=[]
    for part in (sorted(pts),sorted(pts,reverse=True)):
        side=[]
        for p in part:
            while len(side)>1 and orient(side[-2],side[-1],p)<=0:
                side.pop()
            side.append(p)
        out+=side[:-1]
    for p in pts:
        assert all(orient(s,t,p)>=0 for s,t in zip(out,out[1:]+out[:1]))
    return out


def polygons(g,h):
    C=sum(Q(1,2**i) for i in range(g))
    choices=[[(0,1/C,0)]]
    if h==1 and g in (2,3):
        prev=sum(Q(1,2**i) for i in range(g-1))
        choices=[]
        for t in range(2,5):
            u=Q(t-1,t) if t<4 else Q(1)
            choices.append([(0,t/(t+prev),0),(-u,u,1)])
    elif h==1 and g>1:
        choices[0].append((-1,1,1))
    for e in range(0,h+1):
        region=[(1,0,-h),(-1,0,h+1),(0,1,0),(0,-1,C),(1,-1,-e),(-1,1,e+1)]
        for opts in choices:
            for a,b,c in opts:
                ls=region+[(-a,1-b,-c),(-a,-b,1-c)]
                ls.extend((a-d,b-f,c-t) for d,f,t in opts)
                pts=hull(ls)
                if not pts:
                    continue
                vs=[(x,y,a*x+b*y+c) for x,y in pts]
                if len(vs)<=2:
                    yield e,(vs+[vs[0],vs[0]])[:3]
                else:
                    for k in range(1,len(vs)-1):
                        yield e,[vs[0],vs[k],vs[k+1]]


def level_data(g,h,e,vertex):
    H,J,p=vertex
    L=g+e
    # Construct geometric weights in the reverse of depth order.
    early=[p]
    if g>1:
        P=sum(Q(1,2**i) for i in range(1,g))
        early.extend((J-p)/P/2**i for i in range(1,g))
    w=[0]+list(reversed(early))+[1]*e+[H-J-e]
    assert len(w)==L+2 and min(w)>=0 and sum(w)==H and 0<=p<=1
    # Compute mean arm moments directly as mixtures of integer lengths.
    s1=sum(i*(1 if i<=h else H-h) for i in range(1,h+2))
    s2=sum(i*i*(1 if i<=h else H-h) for i in range(1,h+2))
    d=sum(i*w[i] for i in range(1,len(w)))
    return H,w,s1,s2,d


def center(g,arr,N):
    a=Q(1,2*N)
    z=Q(0)
    for H,w,*_ in arr:
        L=len(w)-2
        z+=sum(w[i]*(i-a*i*(2*L+1-i)) for i in range(1,len(w)))
    z*=(1-a)/sum(row[0] for row in arr)
    if g>=2:
        z=max(z,Q(5,3),g-Q(1,2))
    return z


def evaluate(h,row,N,z):
    H,w,s1,s2,d=row
    L=len(w)-2
    out=[]
    for t in range(5):
        a=Q(t,N*(1+t))
        # Recombine the spider mean and its correction in eq. (mean).
        M=(1-a)*(2*(s1-a*s2)+(1-2*a*(h+1))*(d-s1))
        y=sum(w[i]*(i-a*i*(2*L+1-i)-z)**2 for i in range(1,len(w)))
        V=(1-a)*(y-w[1]/4)+H*(a*z*z+2*a+(1-a)/4)
        out.append((M,V,H))
    return out


def powers(vals):
    # Inverse of the Vandermonde matrix at 0,1,2,3,4, scaled by 24.
    rows=[[24,0,0,0,0],[-50,96,-72,32,-6],[35,-104,114,-56,11],
          [-10,36,-48,28,-6],[1,-4,6,-4,1]]
    return [sum(a*b for a,b in zip(row,vals)) for row in rows]


def test(g,h,e,v,depth=0):
    n,c=threshold(h)
    N=max(3*2**(g-1),n)
    arr=[level_data(g,h,e,p) for p in v]
    z=center(g,arr,N)
    entries=[evaluate(h,r,N,z) for r in arr]
    for r,s in combinations_with_replacement(entries,2):
        values=[(1+t)**4*(2*c*m*u-y*k-v0*j) for t,((m,y,j),(u,v0,k)) in enumerate(zip(r,s))]
        if min(powers(values))<=0:
            assert depth<22
            # Split the longest planar side, without using lifted lengths.
            i,j=max(combinations(range(3),2),key=lambda ij:sum(
                (v[ij[0]][q]-v[ij[1]][q])**2 for q in (0,1)))
            p=[(a+b)/2 for a,b in zip(v[i],v[j])]
            t=v[3-i-j]
            a,b=test(g,h,e,[v[i],p,t],depth+1)
            d,f=test(g,h,e,[v[j],p,t],depth+1)
            return a+d,max(b,f)
    return 1,depth


if __name__=="__main__":
    for j in range(5):
        assert powers([i**j for i in range(5)])==[24*int(i==j) for i in range(5)]
    total=[0,0,0]
    print("g initial leaves depth")
    for g in range(1,30):
        count=leaves=depth=0
        for h in range(1,11):
            for e,v in polygons(g,h):
                count+=1
                a,b=test(g,h,e,v)
                leaves+=a
                depth=max(depth,b)
        total[0]+=count
        total[1]+=leaves
        total[2]=max(total[2],depth)
        print(g,count,leaves,depth,flush=True)
    print("Total",*total)
    print("All independent geometric certificates passed.")

