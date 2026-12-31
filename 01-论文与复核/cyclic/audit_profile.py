"""Recheck the derivative tables with a different rational grid, different
exponential reduction, higher Taylor order and smaller error radii.

This process only modifies the imported Python modules in its own memory.
"""
from functools import lru_cache
from math import factorial
import inspect
import verify_information as vi
import verify_unique as vu
import verify_profile as vp
import verify_course as vc

S = 10**48
vi.require(2*S<4**41*factorial(41),"exponential tail")
vi.require(2*S<4**35*factorial(35),"moment tail")


@lru_cache(maxsize=13000)
def exp_at(x):
    # Taylor degree 40 at x/(16*S) with |x/(16*S)| <= 1/4.
    vi.require(abs(x)<=4*S,"reduction domain")
    lo,hi=S,S
    for i in range(40,0,-1):
        l,h=min(x*lo,x*hi),max(x*lo,x*hi)
        den=16*i*S
        lo=S+l//den
        hi=S-((-h)//den)
    lo,hi=lo-1,hi+1
    vi.require(lo>0,"positive reduced exponential")
    for _ in range(4):
        lo,hi=lo*lo//S,(hi*hi+S-1)//S
    return lo,hi


for module in (vi,vu,vp,vc):
    module.S=S
    module.zero=vi.I(0)
    module.one=vi.I(S)
    module.half=vi.I(S//2)
vi.exp_at=vu.exp_at=exp_at
vu.low=70*S//100
vu.high=78*S//100


def reload_function(module,function,old,new):
    src=inspect.getsource(function)
    vi.require(old in src,"source pattern")
    exec(src.replace(old,new),vars(module))


if __name__=="__main__":
    reload_function(vp,vp.check,"n = 7\n    eps = S//10**15","n = 8\n    eps = S//10**16")
    for mode in (0,2):
        vp.check(mode)
    src=inspect.getsource(vc.check_segment)
    vi.require("n,eps = 7,S//10**15" in src,"course source")
    src=src.replace("n,eps = 7,S//10**15","n,eps = 8,S//10**16")
    src=src.replace("run==20","run==18")
    exec(src,vars(vc))
    vc.check()
