"""Exact transitions for the unweighted intersecting-shadow problem.

R is the member size, k the deletion depth, n=2R+T with T>=1.
star means all R-sets containing one specified point.
"winners" returns one-based majority block indices, including all ties.
Python 3.10+, standard library only. See star-transition.md and main/deep-shadows-cn.pdf.
"""
from __future__ import annotations
import argparse
from math import comb, prod
import sys


def sign(x):
    return int(x>0)-int(x<0)


def diff(R: int, k: int, T: int, i: int) -> int:
    """Sign of V_(i+1)-V_i, with H_(R+1)=empty. 1<=i<=R."""
    if i < k:
        return -1
    left = prod(range(i-k+1, i+1)) * (T*(i+k) + 2*k*(R-i))
    right = prod(range(i+1, i+k+1)) * T*i
    return sign(left-right)


def peak(R: int, k: int, T: int) -> tuple[int, ...]:
    """All possible winning indices other than the star, before comparing to it."""
    if not (2 <= k <= R and T >= 1):
        raise ValueError("require 2 <= k <= R and T >= 1")
    B = k*(2*R+T)
    D = B-k*k*(T-2*k)
    top = R if D <= 0 else min(R, max(k, (B*(k*k-1)+D-1)//D))
    if diff(R,k,T,top) <= 0:
        return ()
    lo, hi = top, R
    while hi-lo > 1:
        mid = (lo+hi)//2
        if diff(R,k,T,mid) > 0:
            lo = mid
        else:
            hi = mid
    if diff(R,k,T,hi) == 0:
        return hi, hi+1
    return (hi,)


def outside_sum(a: int, b: int, s: int, lo: int, hi: int) -> int:
    """Sum choose(a,l) choose(b,s-l) for lo <= l <= hi."""
    lo = max(0,s-b,lo)
    hi = min(a,s,hi)
    if lo > hi:
        return 0
    v = total = comb(a,lo)*comb(b,s-lo)
    for l in range(lo,hi):
        v = v*(a-l)*(s-l)//((l+1)*(b-s+l+1))
        total += v
    return total


def score(R: int, k: int, T: int, j: int) -> int:
    """Compute V_j from two hypergeometric sums. No family enumeration."""
    n = 2*R+T
    if j==1:
        return comb(n-1,R-1)-comb(n,R-k)
    w = R-j
    a, b = 2*w+T+1, 2*j-1
    # The block requires at least j points, so at most w points may lie outside.
    return outside_sum(a,b,R,0,w)-outside_sum(a,b,R-k,0,w)


def winners(R: int, k: int, T: int = 1) -> tuple[int, ...]:
    """Maximizing one-based indices. Use only logarithmically many edge tests."""
    other = peak(R,k,T)
    if not other:
        return (1,)
    gap = score(R,k,T,other[0])-score(R,k,T,1)
    if gap>0:
        return other
    return (1,)+other if gap==0 else (1,)


def first_true(lo, predicate):
    """The predicate must be monotone, and true eventually."""
    if predicate(lo):
        return lo
    step=1
    while not predicate(lo+step):
        step *= 2
    hi = lo+step
    while hi>lo+1:
        mid = (lo+hi)//2
        if predicate(mid):
            hi = mid
        else:
            lo = mid
    return hi


def first_extra(R:int, k:int) -> int:
    """First T>=1 at which a star is optimal."""
    if not 2 <= k <= R:
        raise ValueError("require 2 <= k <= R")
    return first_true(1, lambda T: winners(R,k,T)[0]==1)


def first_depth(R:int, T:int=1) -> int:
    """First k>=2 with a star optimal, for fixed R and T."""
    if R<2 or T<1:
        raise ValueError("require R >= 2 and T >= 1")
    return first_true(2, lambda k: k>=R or winners(R,k,T)[0]==1)


def first_rank(b:int, T:int=1) -> int:
    """First R>=b+2 with a star optimal at fixed bottom rank b and T.

    At T=1 this is exactly the threshold for optimality at every T>=1.
    """
    if b<0 or T<1:
        raise ValueError("require b >= 0 and T >= 1")
    return first_true(b+2, lambda R: winners(R,R-b,T)[0]==1)


def last_rank(k:int, T:int=1) -> int:
    """Last R with a star optimal for this k,T. T=1 tests all T>=1."""
    if k<2 or T<1:
        raise ValueError("require k >= 2 and T >= 1")
    return first_true(k, lambda R: winners(R,k,T)[0]!=1)-1


def main():
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    ap=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    sub=ap.add_subparsers(dest="command",required=True)
    descriptions={
        "point":("R k T","all winning block indices at R,k,T"),
        "extra":("R k","first T with a star optimal at fixed R,k"),
        "depth":("R T","first k with a star optimal at fixed R,T"),
        "bottom":("b T","first R with a star optimal at fixed b=R-k,T"),
        "last":("k T","last R with a star optimal at fixed k,T (default T=1)")}
    for name,(params,helptext) in descriptions.items():
        cmd=sub.add_parser(name,help=helptext)
        for arg in params.split():
            if name=="last" and arg=="T":
                cmd.add_argument(arg,type=int,nargs="?",default=1)
            else:
                cmd.add_argument(arg,type=int)
        cmd.add_argument("--score",action="store_true",help="also print the exact maximum")
    v=ap.parse_args()
    try:
        if v.command=="point":
            R,k,T=v.R,v.k,v.T
        elif v.command=="extra":
            R,k,T=v.R,v.k,first_extra(v.R,v.k)
        elif v.command=="depth":
            R,k,T=v.R,first_depth(v.R,v.T),v.T
        elif v.command=="bottom":
            R=first_rank(v.b,v.T)
            k,T=R-v.b,v.T
        else:
            k,R,T=v.k,last_rank(v.k,v.T),v.T
        js=winners(R,k,T)
        print(descriptions[v.command][1])
        print(f"R={R}, r={R-1}, k={k}, b={R-k}, T={T}, n={2*R+T}")
        print("Optimal one-based indices:",*js)
        print("Optimal block sizes:",*(2*j-1 for j in js))
        if v.score:
            print("Maximum score:",score(R,k,T,js[0]))
        if v.command=="last":
            print("First loss at T =",T,"is R =",R+1,"with indices",*winners(R+1,k,T))
        if v.command=="bottom" and T==1:
            print("Threshold valid for all T>=1, in Li-Wu's r notation:",R-1)
    except ValueError as exc:
        ap.error(str(exc))


if __name__ == "__main__":
    main()
