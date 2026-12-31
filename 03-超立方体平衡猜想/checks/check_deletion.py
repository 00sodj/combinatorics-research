"""Capped deletion identity (13) and the level loss in (16), checked separately."""
from fractions import Fraction as F
from itertools import permutations
from math import perm


def tree(v, deleted, d):
    children = []
    rem = deleted | (1<<v)
    for j in range(d):
        w = v ^ (1<<j)
        if not deleted >> w & 1:
            children.append((j,w,rem))
            rem |= 1<<w
    return children


def capped(d):
    even = sum(1<<x for x in range(1<<d) if x.bit_count()%2 == 0)
    nbs = [sum(1<<(x^(1<<j)) for j in range(d)) for x in range(1<<d)]
    indep = [mask for mask in range(1<<(1<<d))
             if all(not (mask>>x & 1) or not mask & nb for x,nb in enumerate(nbs))]
    assert len(indep) == [0,3,7,35,743][d]
    le, lo = F(2,5),F(7,9)
    count = active = 0
    for cap in range(1+(1<<(d-1))):
        entries = [(mask,(even&mask).bit_count()) for mask in indep if (even&mask).bit_count()<=cap]
        law = [(x,i,le**i * lo**(x.bit_count()-i)) for x,i in entries]
        def sums(v,deleted):
            ones = vacant = blocked = 0
            for x,i,w in law:
                if x & deleted: continue
                if (x>>v)&1:
                    ones += w
                else:
                    vacant += w
                    if even>>v & 1 and i == cap and not x & nbs[v]:
                        blocked += w
            return ones,vacant,blocked
        # Probe roots and the first two levels of each reduced subgraph.
        pending = {(v,0) for v in range(1<<d)}
        for depth in range(3):
            nxt = set()
            for v,D in sorted(pending):
                assert not (D>>v)&1
                on,off,blocked = sums(v,D)
                lam = le if even>>v & 1 else lo
                prod = F(1)
                for _,w,sub in tree(v,D,d):
                    included,excluded,_ = sums(w,sub)
                    prod *= excluded / (included+excluded)
                    nxt.add((w,sub))
                assert on/(lam*off) == prod - blocked/off
                count += 1
                active += int(blocked>0)
            pending = nxt
    assert active
    print(f'Q{d}: {count} capped identities, including {active} nonzero cap corrections.')


def losses(d):
    count = [0]*(d+1)
    loss = [0]*(d+1)
    def visit(v,D,word,unused):
        j = len(word)
        kids = tree(v,D,d)
        miss = d-len(kids)
        expected = 0 if j == 0 else 1+int(j>1 and word[-1]<word[-2])
        assert miss == expected
        count[j] += 1
        loss[j] += miss
        for label,w,sub in kids:
            if label in unused:
                visit(w,sub,word+(label,),unused-{label})
    visit(0,0,(),set(range(d)))
    for j,(k,miss) in enumerate(zip(count,loss)):
        assert k == perm(d,j)
        assert miss * 2 == k * (0 if j == 0 else 2 if j == 1 else 3)
    return sum(count)


def symmetry(d):
    # Direct count of all images of one ordered wedge under even translations
    # and coordinate permutations. The centre parity is fixed as odd.
    words = range(1<<d)
    y = 1
    maps = {}
    for p in permutations(range(d)):
        for shift in words:
            if shift.bit_count() % 2: continue
            mid = (1<<p[0]) ^ shift
            triple = (shift,mid,mid^(1<<p[1]))
            maps[triple] = maps.get(triple,0)+1
    assert len(set(maps.values())) == 1
    assert len(maps) == (1<<(d-1))*d*(d-1)
    return len(maps)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Do not use -O')
    for d in range(1,5):
        capped(d)
    print('Distinct-coordinate paths (all lengths through dimension 8):',sum(losses(d) for d in range(1,9)))
    print('Transitive ordered triples in Q2,...,Q6:',[symmetry(d) for d in range(2,7)])
    print('PASS: capped odds, two missing-neighbour cases, parity-preserving symmetries.')
