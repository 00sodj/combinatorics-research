"""Integer recreation of the finite window budget in small-deficit.tex.

Standalone Python 3.10+ with no data files. The proof still needs the analytic
lemmas in the paper. No functions or saved tables from either checker are used.
"""
from bisect import bisect_left
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import groupby
from math import comb

if not __debug__:
    raise SystemExit("Do not disable assertions.")


@cache
def bridge(s, first=0, last=1, start=0):
    """Height DP. Forbid late even zeros and force positive signs in one interval."""
    assert 0 <= start <= start+first <= s and last >= 1
    if last > s:
        return 0
    a = {0: 1}
    for step in range(1, 2*s + 1):
        out = defaultdict(int)
        for h, count in a.items():
            for z in (h-1, h+1):
                if abs(z) > 2*s - step:
                    continue
                if step % 2 and 2*start < step < 2*(start+first) and z < 0:
                    continue
                if not z and 2*(s-last) < step < 2*s:
                    continue
                out[z] += count
        a = out
    return a.get(0, 0)


C = [1] + [bridge(n,n) for n in range(1,36)]
B = [1] + [bridge(n) for n in range(1,36)]
assert all(B[n] == comb(2*n,n) == (n+1)*C[n] for n in range(36))


@cache
def parts(s, r):
    """Full histogram of products over r-part ordered compositions of s."""
    if not r:
        return Counter({1:1}) if s == 0 else Counter()
    h = Counter()
    for x in range(1,s-r+2):
        for y,num in parts(s-x,r-1).items():
            h[y*C[x]] += num
    assert sum(h.values()) == comb(s-1,r-1)
    return h


@cache
def level(n, j):
    """Group positive and negative runs independently, without truncation."""
    out = Counter()
    for rp in range(int(j>0),j+1):
        for rn in range(max(int(n>j),rp-1),min(n-j,rp+1)+1):
            for x,m in parts(j,rp).items():
                for y,l in parts(n-j,rn).items():
                    out[x*y] += (1+(rp==rn))*m*l
    assert sum(out.values()) == comb(n,j)
    assert sum(x*k for x,k in out.items()) == C[n]
    return out


@cache
def raw(n,b):
    h = Counter()
    for j in range(b+1):
        h.update(level(n,j))
    # Keep cumulative counts in descending multiplicity, including all ties.
    values = sorted(h,reverse=True)
    counts = [0]
    sums = [0]
    for x in values:
        counts.append(counts[-1]+h[x])
        sums.append(sums[-1]+x*h[x])
    return counts, sums, values


def word_count(n,x):
    ans = 1
    change = (x ^ (x>>1)) & ((1<<(n-1))-1)
    while change:
        first = (change & -change).bit_length()
        ans *= C[first]
        n -= first
        change >>= first
    return ans*C[n]


@cache
def transferred(n,b):
    # Repeat the downset-preserving moves on explicit complete levels.
    threshold = round(34 * Fraction(29,10)**(n-8) * Fraction(8,5)**(5-b))
    levels = [[] for _ in range(b+1)]
    w = [0]*(1<<n)
    for x in range(1<<n):
        j = x.bit_count()
        if j <= b:
            w[x] = word_count(n,x)
            levels[j].append(x)
    for layer in reversed(levels):
        for x in layer:
            y = (x-1) & x
            while y and w[x] > threshold:
                if w[y] < threshold:
                    d = min(w[x]-threshold,threshold-w[y])
                    assert y != x and (x|y)==x and d > 0
                    w[x] -= d
                    w[y] += d
                y = (y-1) & x
    assert sum(w) == (b+1)*C[n]
    t = [0]
    for value in sorted(w,reverse=True)[:4095]:
        t.append(t[-1]+value)
    return t


@cache
def cap(n,k):
    if k >= 1<<n:
        return Fraction(1)
    b = k.bit_length()-1
    counts, sums, values = raw(n,b)
    z = bisect_left(counts,k)-1
    a = sums[z]+(k-counts[z])*values[z]
    if 6 <= n <= 18 and 100*a > 49*B[n]:
        a = min(a, transferred(n,b)[k])
    return Fraction(min(a,(b+1)*C[n]), B[n])


@cache
def envelope(n,k):
    """All larger sizes, unrolling every possible forced suffix explicitly."""
    assert k and k < 1<<n
    alpha = Fraction(k.bit_length(),max(n,36)+1)
    for m in range(n,36):
        for w in range(k.bit_length()):
            alpha = max(alpha,cap(m-w,k>>w))
    return alpha

def windows():
    # Classify every integer k before making any group maximal.
    coarse = {}
    seen = total = 0
    groups = []
    for m0 in range(14,33):
        z,e = divmod(m0,3)
        D = min(4095,(3+e)*(1<<z)-4)
        ell = D.bit_length()
        count = 0
        for b in range(2,ell):
            for a in range(b+1):
                keys = range(1<<(b-a),1+(D>>a))
                def classify(k):
                    return D//k, (k<<(a+1)) > D+(1<<b)
                for (j,tie),row in groupby(keys,classify):
                    block = list(row)
                    seen += len(block)*(2*ell-1)
                    assert block[-1]-block[0]+1 == len(block)
                    for p in range(2,2*ell+1):
                        rank = max(m0,2*p+b+int(tie))
                        r = p+a
                        alpha = envelope(rank-r,block[-1])
                        assert 2*alpha.numerator <= alpha.denominator
                        key = (p,a,j)
                        if key not in coarse or coarse[key] < alpha:
                            coarse[key] = alpha
                        count += 1
        groups.append(count)
        total += count
    assert groups == [2067,2483,3211,4770,5490,7020,10013,11849,14943,20197,
                      23446,29279,39459,45570,56658,74290,84732,105087,105110]
    print(f"Ranks 14..32: {seen} integer k instances, {total} groups.",flush=True)

    # Collapse only cases with literally identical interval and rejection cap.
    candidates = defaultdict(dict)
    for (p,a,j), alpha in coarse.items():
        for d in range(a+1):
            for u in range(p):
                L = j>>(u+d)
                if not L:
                    break
                n = p+a-d-u
                if (n+1)*alpha.numerator <= alpha.denominator:
                    continue
                row = candidates[n,u,d]
                if L not in row or alpha > row[L]:
                    row[L] = alpha
    # For each interval retain the maximal elements, directly by pairwise order.
    keep = []
    for window, row in candidates.items():
        n,u,d = window
        pairs = [(L, z) for L,z in row.items() if 2*(cap(n,L)+z)>1]
        for L,z in pairs:
            if not any(t>L and y>=z for t,y in pairs):
                keep.append((n,u,d,L,z))
    assert len({v[:3] for v in keep})==148 and len(keep)==1557
    assert max(sum(v[:3]) for v in keep)==20
    print(f"Undominated windows: {len(keep)} on 148 triples.",flush=True)
    return keep

@cache
def word_groups(n):
    """Enumerate every pair, fixing the first sign as positive."""
    groups = defaultdict(Counter)
    full = (1 << n)-1
    for x in range(1,full,2):
        change = (x ^ (x>>1)) & (full>>1)
        a = (change & -change).bit_length()
        b = n-change.bit_length()
        z,rem = divmod(word_count(n,x), C[a]*C[b])
        assert not rem
        groups[a,b][z] += 1
    assert sum(sum(h.values()) for h in groups.values()) == (1<<(n-1))-1
    return [(a,b,h,sum(z*f for z,f in h.items())) for (a,b),h in groups.items()]


def recheck(keep):
    tests = ties = 0
    by_shape = defaultdict(list)
    for n,u,d,L,alpha in keep:
        by_shape[n,u,d].append((L,alpha))
    for (n,u,d),cases in by_shape.items():
        r = n+u+d
        for h in range(1,r+1):
            source = bridge(r,0,h)
            const = bridge(r,n,h,u)
            assert source == 2*sum(B[r-i]*C[i-1] for i in range(h,r+1))
            terms = []
            lhs = rhs = 0
            for a,b,dist,s in word_groups(n):
                left = bridge(a+u,a)*bridge(b+d,b,h)
                right = C[a]*C[b]
                assert left*C[n] <= right*const
                lhs += left*s
                rhs += right*s
                terms.append((2*B[n]*left, source*right, dist))
            assert 2*(lhs+const)==source and 2*(rhs+C[n])==B[n]

            for L,alpha in cases:
                # Orient as ordinary minus 2*alpha times projected. Omit
                # the largest positive margins first, with exact multiplicities.
                margin = source*rhs*alpha.denominator-2*B[n]*lhs*alpha.numerator
                if L>1:
                    pos = []
                    for x,y,dist in terms:
                        g = y*alpha.denominator-x*alpha.numerator
                        if g>0:
                            pos.extend((g*w,freq) for w,freq in dist.items())
                    count = L-1
                    for value,freq in sorted(pos,reverse=True):
                        take = min(count,freq)
                        margin -= take*value
                        count -= take
                        if not count:
                            break
                assert margin>=0, (n,u,d,h,L,alpha,margin)
                ties += int(margin==0)
                tests += 1
    assert tests==18351
    print(f"Deletion budgets: {tests} checked, {ties} zero final margins.")
    print(f"Subset transfers: {transferred.cache_info().currsize} complete tables.")


if __name__ == "__main__":
    recheck(windows())
    print("PASS")
