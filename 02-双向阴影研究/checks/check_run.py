"""Exact run-endpoint rule and failure examples, using only integer counts."""

from fractions import Fraction
from math import lcm,comb
from pathlib import Path
import sys

import check_linear as core

def file_for(m):
    return Path(__file__).with_name(f"run-m{m}.json.gz")


def rule(m):
    paths = core.counts(m,0,0)
    total = sum(paths)
    masses = [Fraction(2*x,total) for x in paths]
    edges = []
    for s in reversed(range(1,1<<m)):
        weights = []
        for i in range(m):
            if not (s>>i)&1:
                continue
            left = (s>>(i-1))&1 if i>0 else 0
            right = (s>>(i+1))&1
            weight = 2-left-right
            if weight:
                weights.append((i,weight))
        scale = masses[s]/sum(w for _,w in weights)
        for i,w in weights:
            value = w*scale
            edges.append((s,i,value))
            masses[s^(1<<i)] += value
    D = lcm(*(v.denominator for _,_,v in edges))
    return D,[(s,i,int(v*D)) for s,i,v in edges]


def verify(m):
    import gzip,json
    D,edges = rule(m)
    with gzip.open(file_for(m),"rt",encoding="ascii") as source:
        denominator,flows,_ = json.load(source)
    if not (type(denominator) is int and denominator>0):
        raise ValueError("Invalid denominator")
    if sorted((s,i,v*denominator) for s,i,v in edges)!=sorted((s,i,w*D) for s,i,w in flows):
        raise ValueError("The deletion flow differs from the stated rule")
    saved=core.file_for
    try:
        core.file_for=file_for
        core.verify(m)
    finally:
        core.file_for=saved


def failure():
    m=10
    D,edges=rule(m)
    for k,h,i,T in [(1,0,8,[1,2,3,10]), (1,1,6,[1,2,9,10])]:
        required=1<<(i-1)
        disjunction=sum(1<<(j-1) for j in T)
        def accept(mask):
            return bool(mask&required and mask&disjunction)
        high=core.counts(m,k,h)
        residual=core.target(m,k,h,D,edges)
        count=sum(y for s,y in enumerate(high) if accept(s))
        diff=Fraction(sum(y for s,y in enumerate(residual) if accept(s)),D)
        if diff>=0:
            raise ValueError("The claimed counterexample fails")
        print(f"m=10, (k,l)=({k},{h}), i={i}, T={T}, "
              f"high count {count}, count discrepancy {diff}, density discrepancy {diff/sum(high)}")


if __name__=="__main__":
    ranks = [int(x) for x in sys.argv[1:]] or list(range(2,10))
    for m in ranks:
        verify(m)
    failure()
    print("Every listed identity and both failures were verified exactly.")
