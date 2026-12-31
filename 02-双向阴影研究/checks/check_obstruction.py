"""Exact arithmetic for the linear-selection obstruction."""

from math import comb, isqrt
from fractions import Fraction


def windows(labels):
    # State is (number of up-steps, whether a prescribed sign is positive).
    T=2*max(labels)-1
    marks={2*i-1 for i in labels}
    state={(0,False):1}
    for t in range(1,T+1):
        nxt={}
        for (u,ok),v in state.items():
            for w in (u,u+1):
                key=(w,ok or (t in marks and 2*w>t))
                nxt[key]=nxt.get(key,0)+v
        state=nxt
    empty=[state.get((u,False),0) for u in range(T+1)]
    return T,empty


def prices(m,k):
    # Number of positive marks on a walk ending at 2k. At the first
    # mark, the first step must be an up-step. For j>=1, formula (6)
    # gives twice the change from j to j+1.
    out=[comb(2*m-1,m+k-1)]
    central=1
    lifted=comb(2*m,m+k)
    for j in range(1,m):
        h=m-j
        central=central*2*(2*j-1)//j
        lifted=lifted*((h+1)**2-k*k)//(2*(h+1)*(2*h+1))
        numerator=k*central*lifted
        if numerator%(2*h):
            raise ArithmeticError("Invalid step count")
        out.append(out[-1]+numerator//(2*h))
    if out[-1]!=comb(2*m,m+k):
        raise ArithmeticError("The last mark must be positive")
    return out


def gap(m,L=(1,2,3,10)):
    T,empty=windows(L)
    if T>m:
        raise ValueError("The two windows overlap")
    N=comb(2*m,m)
    P=sum(v*comb(2*m-T,m-u) for u,v in enumerate(empty))
    Q=sum(v*w*comb(2*m-2*T,m-T-u+j)
          for u,v in enumerate(empty) for j,w in enumerate(empty)
          if 0<=m-T-u+j<=2*m-2*T)
    if m<88:
        u4=comb(2*m,m+4)
        u5=comb(2*m,m+5)
        U=13*u4*u5
        b=[6*u5*x+7*u4*y for x,y in zip(prices(m,4),prices(m,5))]
    else:
        k=(isqrt(m)+1)//2
        U=comb(2*m,m+k)
        b=prices(m,k)
    A=min(b)
    C=min(x+y-2*A for x,y in zip(b,b[::-1]))
    B=sum(b[i-1]-A for i in L)
    W=C*(N-2*P+Q)-2*A*(P-Q)-N*B
    if not (C>0 and W>0):
        raise ValueError(f"No obstruction at rank {m}")
    return Fraction(W,N*U)


if __name__=="__main__":
    for lower,upper in [(79,87),(88,624)]:
        delta,m=min((gap(m),m) for m in range(lower,upper+1))
        if delta<=Fraction(1,12000):
            raise ValueError("The stated uniform lower bound fails")
        print(f"m={lower}..{upper}: minimum at m={m}, "
              f"normalized gap {float(delta):.12g}, exactly greater than 1/12000")
    print("All 546 ranks verified using integer arithmetic.")
