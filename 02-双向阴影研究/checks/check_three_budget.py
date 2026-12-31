"""Independent integer check for Three mandatory blocks and 127 missing pairs.

Python 3.10+ stdlib. Keep check_window_budget.py next to this script.
The only input data are the proposed integer vectors. Optionally give
the path to three-block-weights.json as the first command-line argument.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import accumulate
from pathlib import Path
import json
import sys

if not __debug__:
    raise SystemExit("Please keep assertions enabled.")

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from check_window_budget import B, C, cap, transferred, word_count, bridge, word_groups


@cache
def sharpen(n,k):
    if not k:
        return Fraction(0)
    old = cap(n,k)
    if not (6 <= n <= 10 and old > Fraction(1,2) and k < 1<<n):
        return old
    j = k.bit_length()-1
    assert j >= 1
    best = transferred(n,j-1)[k]
    # Include the entire subcube of one largest member, then greedily
    # fill at most k-2^j slots outside it, ignoring downward closure.
    order = sorted(((word_count(n,x),x) for x in range(1<<n)
                    if x.bit_count() <= j),reverse=True)
    for a in range(1<<n):
        if a.bit_count() != j:
            continue
        free = k-(1<<j)
        mass = 0
        for w,x in order:
            if x & ~a == 0:
                mass += w
            elif free:
                mass += w
                free -= 1
        best = max(mass,best)
    return min(old,Fraction(best,B[n]))


@cache
def window(n,u,d,L,alpha):
    if not L or alpha*(n+1)<=1 or alpha+sharpen(n,L)<=Fraction(1,2):
        return True
    # Check the deletion test using height DP and all the middle products
    # from an explicit enumeration of words. No truncation of pair counts.
    for h in range(n+u+d,0,-1):
        source = bridge(n+u+d,0,h)
        total = 0
        discounts = []
        for x,y,hist,wt in word_groups(n):
            orig = C[x]*C[y]*source*alpha.denominator
            cost = 2*bridge(x+u,x)*bridge(y+d,y,h)*B[n]*alpha.numerator
            total += (orig-cost)*wt
            if orig>cost and L>1:
                discounts.extend(((orig-cost)*v,num) for v,num in hist.items())
        left = L-1
        for v,num in sorted(discounts,reverse=True):
            used = min(left,num)
            left -= used
            total -= v*used
            if not left:
                break
        if total < 0:
            return False
    return True


@cache
def leftalpha(z,c,k):
    return max(sharpen(z-w,k>>w) for w in range(c) if k>>w)


def cutoff(p,b,c,D):
    # Test all k, even values beyond the first failure in a direction.
    # Take the smallest upper cutoff across all locations and failures.
    upper = D
    for a in range(b+1):
        r = p+a
        for k in range(1<<(b-a),1+(D>>a)):
            x = leftalpha(b+c-a,c,k)
            ok = 2*x<=1 and all(window(v-u,u,r-v,D//(k<<(r-v+u)),x)
                                for v in range(p,r+1) for u in range(p))
            if not ok:
                upper = min(upper,(k<<a)-1)
    return upper


def ordinary(p,b,c,D):
    lo = cutoff(p,b,c,D)
    if lo==D:
        return 0
    hi = cutoff(c,b,p,D)
    assert lo+hi+2>D+(1<<b), (p,b,c,D,lo,hi)
    return 1

def ones(n):
    return (1<<n)-1


def count(n,x):
    return word_count(n,x) if n else 1


def side_hits(m,Y,p):
    # The cut at i reaches p iff the last zero strictly before p is < i.
    # Split at the excursion containing p, on the original signed path.
    weights = []
    for l in range(p):
        first = count(l,Y & ones(l))
        z = Y >> l
        total = 0
        for r in range(l+1,m+1):
            if (z & ones(r-l)) not in (0,ones(r-l)):
                break
            if r>=p:
                total += C[r-l-1] * count(m-r,Y>>r)
        weights.append(first*total)
    hits = tuple(accumulate(weights,initial=0))
    assert hits[-1]==word_count(m,Y)
    return hits


@cache
def end_factor(a,i,p):
    # a leading positive signs after forcing. The excursion around i is
    # freely signed, the part after it must stay nonnegative. Return both
    # the unrestricted count and the count when the cut misses position p.
    if i==0:
        return C[a],C[a]
    if i>a:
        return 0,0
    total = missed = 0
    for l in range(i):
        for r in range(i,a+1):
            w = 2*B[l]*C[r-l-1]*C[a-r]
            total += w
            if r<p:
                missed += w
    return total,missed


def lists(p,b,c,R):
    # Scan the entire cube. Count eligible subsets by inclusion-exclusion
    # over the nonempty subcollections of the full blocks.
    m = p+b+c
    full = ones(m)
    A,G,Z = ones(p),ones(b)<<p,ones(c)<<(p+b)
    prefix,suffix = ones(p+b+1),full ^ ones(p-1)
    for y in range(1<<m):
        block = y&A,y&G,y&Z
        abc = (A,G,Z)
        bits = sum(1<<i for i in range(3) if block[i]==abc[i])
        if not bits:
            continue
        if 0 in block:
            yield 0,y
        elif (bits&5) and y&prefix!=prefix and y&suffix!=suffix:
            need = 0
            for sub in range(1,8):
                if sub & ~bits:
                    continue
                num = 1
                for j in range(3):
                    if not sub>>j&1:
                        num *= ones(block[j].bit_count())
                need += num if sub.bit_count()%2 else -num
            assert need>0
            if need<=R:
                yield (1 if bits&1 else 2),y


def grouped_words(p,b,c,R):
    m = p+b+c
    bonus = 0
    mandatory = set()
    groups = Counter()
    for kind,y in lists(p,b,c,R):
        rev = int(f"{y:0{m}b}"[::-1],2)
        left = side_hits(m,y,p)
        right = side_hits(m,rev,c)
        if kind==0:
            mandatory.add(y)
            bonus += left[-1]
        # Factor out the first and last positive runs; the inner word
        # begins and ends negative and can never be touched by the cut.
        a = ((y+1)&(-y-1)).bit_length()-1
        z = ((rev+1)&(-rev-1)).bit_length()-1
        assert a+z<m
        middle = word_count(m-a-z,(y>>a)&ones(m-a-z))
        assert C[a]*C[z]*middle == left[-1] == right[-1]
        groups[kind,a,z,middle,left,right] += 1
    assert len(mandatory) == 2*((1<<p)+(1<<b)+(1<<c)-3)
    assert all(ones(m)^y in mandatory for y in mandatory)
    return bonus,groups


@cache
def miss(m,i,h,j):
    # The unique excursion (l,r] at j has to avoid both cut ends.
    return sum(B[l]*2*C[r-l-1]*B[m-r]
               for l in range(i,j) for r in range(j,m-h+1))


@cache
def event(m,i,h,p,q):
    # Count paths with a zero at least once in each of [i,p)
    # and [q,m-h]. If either interval is empty E is certain.
    if i>=p or m-h<q:
        return B[m]
    data = {(0,int(i==0)):1}
    for t in range(1,2*m+1):
        nxt = Counter()
        for (z,code),num in data.items():
            for x in (z+1,z-1):
                if abs(x)>2*m-t:
                    continue
                mark = code
                if not x:
                    if i<=t//2<p:
                        mark |= 1
                    if q<=t//2<=m-h:
                        mark |= 2
                nxt[x,mark] += num
        data = nxt
    assert sum(data.values())==B[m]
    return B[m]-data[0,3]

def three(p,b,c,R,rows,totals):
    m,q = p+b+c,p+b+1
    forced, groups = grouped_words(p,b,c,R)
    Q = 10**6
    assert B[m]>forced
    # Assign the normalized certificate once per value of k, outside all cuts.
    cert = {}
    for low,high,*w in rows:
        assert all(type(x) is int for x in (low,high,*w))
        assert len(w)==q-p+1 and min(w)>=0 and 0<=low<=high<=R
        mass_margin = 2*B[m]*sum(w) - Q*(B[m]-forced)
        assert mass_margin>=0
        totals["mass"] += 1
        totals["equal_mass"] += int(mass_margin==0)
        for k in range(low,high+1):
            assert k not in cert
            cert[k]=w
    assert set(cert)==set(range(R+1))
    tested = 0
    for i in range(m+1):
        for h in range(m+1):
            totals["all"] += 1
            if not i+h:
                assert event(m,i,h,p,q)==0
                continue
            if i>=q or h>=m-p+1 or i+h>=m:
                assert all(miss(m,i,h,j)==0 for j in range(p,q+1))
                continue
            tested += 1
            E = event(m,i,h,p,q)
            hits = [B[m]-miss(m,i,h,j) for j in range(p,q+1)]
            assert 0<=min(hits)<=max(hits)<=E<=B[m]
            base = E
            losses = [None,[],[]]
            for (kind,a,z,middle,l,r),num in groups.items():
                lt,l0 = end_factor(a,i,p)
                rt,r0 = end_factor(z,h,c)
                g = middle*(lt*rt-l0*r0)
                old = max(l[min(p,i)],r[min(c,h)])
                assert 0<=g<=E and 0<=old<=E
                if kind==0:
                    base += num*(old-2*g)
                elif g>old:
                    losses[kind].extend([g-old]*num)
            costs = [list(accumulate(sorted(row,reverse=True)[:R]+[0]*R,initial=0))
                     for row in losses[1:]]
            for k,w in cert.items():
                lhs = 2*sum(x*y for x,y in zip(w,hits))
                rhs = Q*max(0,base-2*(costs[0][k]+costs[1][R-k]))
                assert lhs<=rhs,(p,b,c,k,i,h,lhs,rhs)
                totals["budgets"] += 1
                totals["equal"] += int(lhs==rhs)
    return tested


def main():
    if len(sys.argv)>1:
        file = Path(sys.argv[1])
    else:
        f = "three-block-weights.json"
        file = next(path for path in (HERE/f,HERE.parent/"smalldeficit"/"threeblocks"/f)
                    if path.is_file())
    rows = json.loads(file.read_text(encoding="utf-8"))
    vectors = {(p,b,c):z for p,b,c,z in rows}
    assert len(rows)==len(vectors)
    totals = Counter()
    for m,D in zip(range(14,20),(127,159,191,223,255,255)):
        assert 64*D*D < 81*(1<<m)
        tally = [0]*6
        for p in range(2,m):
            for c in range(p,m-p-1):
                b = m-p-c
                if 1<<b > D:
                    continue
                tally[0] += 1
                tally[1] += ordinary(p,b,c,D)
                rem = D+3-(1<<p)-(1<<c)-(1<<b)
                if rem>=0:
                    block = vectors.pop((p,b,c))
                    tally[2] += 1
                    tally[3] += len(block)
                    tally[4] += three(p,b,c,rem,block,totals)
                    tally[5] += rem+1
        print(f"m={m} D={D} ordinary, reverse, triples, vectors, cuts, splits:",*tally,flush=True)
        for i,count in enumerate(tally):
            totals[i]+=count
    assert not vectors and totals[3]==52
    print("Grand totals:",*(totals[i] for i in range(6)))
    assert totals["mass"] == totals[3]
    print("Normalization checks:",totals["mass"],"at equality:",totals["equal_mass"])
    print("All cuts:",totals["all"],"individual split/cut tests:",totals["budgets"],
          "at equality:",totals["equal"])
    print("PASS")


if __name__ == "__main__":
    main()
