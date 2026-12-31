"""Finite tests of the deletion and partition rules in tails §§15–17.

This does not use or approximate a limiting probability. All arithmetic here
is on integers. Each node retains its full deleted set for one calculation.
The other calculation uses only the suffix and the order on coordinates.
"""
from collections import Counter
from itertools import product
from math import perm

CASES = [
    (3,7,46,0), (4,9,2065,108), (5,9,75307,6090),
    (6,8,229882,111000), (7,7,222881,183330), (8,6,111225,61320)
]

def suffix_deleted(word):
    # Translate the current vertex to 0. Accumulate earlier centres backwards.
    # A centre one step away has been deleted. A centre two steps away
    # can delete one of our neighbours as its earlier sibling.
    repeated=len(word)-len(set(word))
    width=2*repeated+2
    missing=0
    diff=0
    for step in word[-width:][::-1]:
        diff ^= step
        if diff.bit_count()==1:
            missing |= diff
        if diff.bit_count()==2:
            low=diff & -diff
            high=diff ^ low
            if low < step:
                missing |= high
            if high < step:
                missing |= low
    return missing, int(len(word)>width and repeated>0)

def walk(d,depth):
    directions=[1<<i for i in range(d)]
    count=shorter=0
    def extend(v,deleted,word,seen):
        nonlocal count,shorter
        count+=1
        expected=sum(b for b in directions if v^b in deleted)
        got,flag=suffix_deleted(word)
        assert got == expected and not (got & ~seen), (v,word,got,expected)
        shorter+=flag
        if len(word)==depth:
            return
        forbidden=deleted | {v}
        for b in directions:
            w=v^b
            if w not in forbidden:
                extend(w,forbidden,word+(b,),seen|b)
                forbidden.add(w)
    extend(0,set(),(),0)
    return count,shorter

def pattern(word):
    ranks={}
    return tuple(ranks.setdefault(b,len(ranks)) for b in word)

def test_partitions():
    words=patterns=0
    for d in range(2,8):
        for size in range(d+1):
            freq=Counter(pattern(w) for w in product(range(d),repeat=size))
            assert sum(freq.values())==d**size
            for pi,actual in freq.items():
                k=len(set(pi))
                assert actual==perm(d,k)
                patterns+=1
            words+=d**size
    print("Word counts:",words,"words,",patterns,"partition counts, d=2..7.")

def main():
    total=0
    for d,depth,n,short in CASES:
        cnt,flag=walk(d,depth)
        assert (n,short)==(cnt,flag),(d,cnt,flag)
        total+=cnt
        print(f"Q{d} through depth {depth}: {cnt} prefixes, {flag} shortened suffixes with repeats")
    assert total==641406
    test_partitions()
    print("PASS: deletion sets match suffixes on",total,"prefixes. Partition multiplicities exact.")
if __name__=="__main__":
    main()
