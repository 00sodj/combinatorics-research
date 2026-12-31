"""Independent finite audit of the exact five-sign test.

Enumerate signed path segments, with no reflection formula, and check
every rank in the strictness loop using the two possible nearby cutoffs.
The proof and its main integer verifier are sharp-band.tex and
check_sharp_band.py.
"""
from collections import Counter
from itertools import product
from math import comb, prod
from check_sharp_band import critical

def segments(t):
    # End paths of length 2t-1. Their sign constraints at odd steps are
    # equivalent to staying nonnegative for the full segment.
    n=2*t-1
    table=Counter()
    for paths in product((-1,1),repeat=n):
        z=0
        for i,d in enumerate(paths):
            z+=d
            if i%2==0 and z<0:
                break
        else:
            table[paths.count(1)]+=1
    assert sum(table.values())*2 == comb(2*t,t)
    return table

def segment_eval(m,k,one,pair):
    # For a specified reversed path of 9 steps, the probability of its
    # pattern is hypergeometric divided by its number of permutations.
    den=comb(2*m,9)
    total=0
    for j,mul in one.items():
        x=mul*comb(m-k,j)*comb(m+k,9-j)
        total+=x*(362880//comb(9,j))
    left=(total,den*362880)
    den=comb(2*m,18)
    total=0
    for j,mul in pair.items():
        x=mul*comb(m,j)*comb(m,18-j)
        total+=x*(6402373705728000//comb(18,j))
    right=(total,den*6402373705728000)
    return left[0]*right[1]-2*right[0]*left[1],left[1]*right[1]

def main():
    one=segments(5)
    pair=Counter()
    for i,u in one.items():
        for j,v in one.items():
            pair[i+j]+=u*v
    tests=0
    for m in range(2048,10000):
        k=(19315736059858*m+92200000000000)//10**14+1
        while segment_eval(m,k,one,pair)[0]>0:
            k+=1
        x,y=segment_eval(m,k-1,one,pair)
        assert x*10**10>y
        assert k==critical(m)[0]
        tests+=1
    print('Enumerated nine steps: terminal counts by majority size',sorted(one.items()))
    print('Strictness and threshold checked through independent counts at',tests,'ranks.')
    print('PASS: direct end-segment audit.')

if __name__=='__main__':
    main()
