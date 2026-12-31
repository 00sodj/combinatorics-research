"""Small independent checks for the integer inequalities in star-monotone.md."""
from math import comb
from fractions import Fraction as Q


def check(p,*msg):
    if not p:
        raise ArithmeticError(msg)

def catalan(R,T):
    return T*comb(2*R+T,R)//(2*R+T)

def deficits(R,T):
    row=[0,0]
    d=catalan(R,T)
    c=1
    for i in range(1,R):
        w=R-i+1
        d=d*w*(w+T)//((2*w+T-2)*(2*w+T-1))
        c=c*(4*i-2)//i
        row.append(row[-1]+c*d//2)
    return row

def verify():
    check(Q(37,54)<Q(56,81))
    check(Q(1,29)>Q(5,3)-2*Q(81649,100000) and Q(81649,100000)**2<Q(2,3))
    check(all(29*(k-1)>=4*k*k for k in range(2,7)))
    check(Q(8*49,29*29*36)+Q(2,29*6)<Q(1,36))
    check(Q(85*88**2,3*90**3)>Q(29,100) and Q(3,88)<Q(19,100)**2)
    print("All numerical inequalities passed.")
    checked=middle=fixed=0
    for R in list(range(2,101))+[114,150,200,360,500,750,1000,1400,2000]:
        for T in list(range(1,12))+[29,100] if R<=100 else [1,2,3,4,5,7,10,21,80]:
            old=deficits(R,T)
            new=deficits(R+1,T)
            for j in range(2,R+1):
                check(2*j*new[j+1]>4*(2*j-1)*old[j],R,T,j)
                checked+=1
                if R>=88 and 36*T*(T+1)<R and j>=(2*R+2)//3:
                    check(new[j+1]<4*old[j],R,T,j)
                    middle+=1
            if R>100:
                continue
            ratios=[Q((2*v+T)*(2*v+T+1),4*(v+1)*(v+T+1)) for v in range(R)]
            suffix=ratios.copy()
            for v in range(R-2,-1,-1):
                suffix[v]=max(ratios[v],suffix[v+1])
            for k in range(2,R+1):
                for i in range(1,R):
                    w=R-i
                    if i<k:
                        continue
                    # Exact factor of growth of a positive increment,
                    # without the auxiliary estimate on the zero.
                    D=comb(2*i,i)
                    f=comb(2*i,i-k)
                    y=f*(T*(i+k)+2*k*w)-T*i*D
                    if y<=0:
                        continue
                    if 3*(i+1)>2*R and 29*T*(k-1)<2*R:
                        continue
                    check(ratios[w]*(y+2*k*f)>suffix[w]*y,R,T,k,i)
                    fixed+=1
    print("Fixed-bottom deficit comparisons",checked)
    print("Catalan overlap comparisons",middle)
    print("Fixed-index positive increments",fixed)


if __name__=="__main__":
    verify()
