"""Finite checks for the first family outside a prescribed optimum.

No imports from any proof generator or other file. Run with Python 3.10+,
with assertions enabled. The proof for arbitrary sizes is in trace-stability.
"""
from math import comb
from itertools import product
from functools import lru_cache

def expressions(s,r,d):
    assert 1 <= d < min(s,r)
    loss = 0
    m = s+r-1
    for i in range(1,d+1):
        a,b = comb(2*s-1,s-i),comb(2*r-1,r-i)
        p,t = comb(s+d-1,d-i),comb(r+d-1,d-i)
        loss += p*b+t*a-2*p*t
    def side(j):
        n,k,u = 2*j-1,j-1,j-d
        count = comb(n,k)
        fixed = comb(n-u,k-u)
        return count-2*fixed, count-fixed-comb(n-u,k)
    A,X = side(s)
    B,Y = side(r)
    assert (X>0)==(s>=d+2) and (Y>0)==(r>=d+2)
    assert A>0 and B>0
    if X:
        assert A>=4
    if Y:
        assert B>=4
    choices = [v for (v,num) in ((B,X),(A,Y)) if num]
    delta = min(choices,default=None)
    count = (X if B==delta else 0)+(Y if A==delta else 0)
    return comb(2*m,m)//2-loss,delta,count

@lru_cache(None)
def traces(n,k):
    return [j for j in range(1<<n) if j.bit_count()==k]

def middle(s,r):
    for i in range(1,min(s,r)+1):
        for x,y in product(traces(2*s-1,s-i),traces(2*r-1,r-i)):
            yield x,y
            yield ((1<<(2*s-1))-1)^x,((1<<(2*r-1))-1)^y

def subset(u,x):
    return u&x == u

def base(M,s,u,v):
    return frozenset((x,y) for x,y in M if
        ((subset(u,x) and subset(v,y)) if x.bit_count()<s else (x&u and y&v)))

def exceptional(M,s,u,v):
    """Direct one-row/column modifications using actual high members."""
    out = set()
    for flip in (False,True):
        def pair(x,y):
            return (y,x) if flip else (x,y)
        left,right = pair(u,v)
        rows = {pair(x,y)[0] for x,y in M if x.bit_count()==s-1}
        for row in rows:
            if not row&left or subset(left,row):
                continue
            def take(a,b):
                x,y = pair(a,b)
                if a.bit_count()<s:
                    return (subset(left,x) or x==row) and subset(right,y)
                return x&left and x&row and y&right
            out.add(frozenset((a,b) for a,b in M if take(a,b)))
    return out

def meets(F):
    # Projection checks also compare each trace with itself.
    for j in (0,1):
        X = {p[j] for p in F}
        assert all(a&b for a in X for b in X)

@lru_cache(None)
def maximal(n):
    """All self-dual increasing tables by complementary pairs, n <= 5."""
    assert n<=5
    full = (1<<n)-1
    out = []
    # Extend choices whenever a selected support meets all preceding ones.
    # There is a unique representative of every complementary pair below 2^(n-1).
    def visit(t,X):
        if t==1<<(n-1):
            out.append(frozenset(X))
            return
        for z in (t,full^t):
            if z and all(z&x for x in X):
                visit(t+1,X+[z])
    visit(0,[])
    return out

def check_tables(M,s,r,u,v,H,expected):
    """Any admissible family can be extended to the product of maximal
    intersecting projection upsets. So the optimum over families not
    contained in H, and all maximizers, occur in this list."""
    seen = set()
    candidates = 0
    for L in maximal(2*s-1):
        if u not in L:
            continue
        for R in maximal(2*r-1):
            if v not in R:
                continue
            candidates += 1
            F = frozenset((x,y) for x,y in M if x in L and y in R)
            if not F<=H:
                seen.add(F)
    n = max(map(len,seen),default=0)
    assert {F for F in seen if len(F)==n} == expected
    return candidates

def check_examples():
    products=witnesses=small=0
    for s,r in product(range(2,5),repeat=2):
        M = list(middle(s,r))
        m = s+r-1
        assert len(set(M))==len(M)==comb(2*m,m)
        for d in range(1,min(s,r)):
            u,v = (1<<(s-d))-1,(1<<(r-d))-1
            H = base(M,s,u,v)
            best,delta,howmany = expressions(s,r,d)
            assert len(H)==best and (u,v) in H
            meets(H)
            C = exceptional(M,s,u,v)
            winners = set()
            for F in C:
                assert (u,v) in F and not F<=H
                assert delta is not None and len(H)-len(F)>=delta
                meets(F)
                witnesses+=1
                if len(H)-len(F)==delta:
                    winners.add(F)
            assert len(winners)==howmany
            if max(s,r)<=3:
                products+=check_tables(M,s,r,u,v,H,winners)
                small+=1
            print(f's={s} r={r} d={d} optimum={best} extra={delta} outside_optima={howmany}')
    return products,witnesses,small

def arithmetic():
    count=0
    for A,B in product(range(1,36),repeat=2):
        for h,j in product(range(A),range(B)):
            e=h*B+j*A-2*h*j
            assert e>=0 and (e==0)==(h==j==0)
            if h:
                assert e-B==(h-1)*(B-j)+j*(A-h-1)>=0
                if A>=3:
                    assert (e==B)==(h==1 and j==0)
            if j:
                assert e-A==(j-1)*(A-h)+h*(B-j-1)>=0
                if B>=3:
                    assert (e==A)==(j==1 and h==0)
            count+=1
    return count

def groups(s,r):
    m=s+r-1
    grids=[]
    for i in range(1,min(s,r)+1):
        grids.append((traces(2*s-1,s-i),traces(2*r-1,r-i)))
    assert sum(len(a)*len(b) for a,b in grids)==comb(2*m,m)//2
    return grids

def forced_projection(K,s,r):
    return [
        ({x for x in L if any(subset(u,x) for u,v in K)},
         {y for y in R if any(subset(v,y) for u,v in K)})
        for L,R in groups(s,r)]

def escape_list(K,s,r):
    """Implement both theorems using grids and the eligibility test."""
    grids=groups(s,r)
    forced=forced_projection(K,s,r)
    def fill(fixed):
        G=set()
        for (L,R),(P,Q) in zip(grids,fixed):
            G.update(product(P,Q))
            G.update((((1<<(2*s-1))-1)^x,((1<<(2*r-1))-1)^y)
                     for x,y in product(set(L)-P,set(R)-Q))
        assert K<=G
        meets(G)
        return frozenset(G)
    H=fill(forced)
    d=sum(bool(P) for P,Q in forced)
    assert d==sum(bool(Q) for P,Q in forced)<len(grids)
    out=set()
    for i in range(d+1):
        L,R=grids[i]
        P,Q=forced[i]
        def available(j):
            return [x for x in set(grids[i][j])-forced[i][j]
                    if x and all(x&e[j] for e in K)
                    and (i==0 or all(not subset(x,u) or u in forced[i-1][j]
                                     for u in grids[i-1][j]))]
        U,V=available(0),available(1)
        if i<d:
            options=[({u},set(),len(R)-2*len(Q)) for u in U]
            options.extend((set(),{v},len(L)-2*len(P)) for v in V)
        else:
            options=[({u},{v},len(L)+len(R)-2) for u,v in product(U,V)]
        for rows,cols,fee in options:
            assert fee>0
            new=forced.copy()
            new[i]=P|rows,Q|cols
            candidate=fill(new)
            assert not candidate<=H and len(H)-len(candidate)==fee
            assert candidate not in out
            out.add(candidate)
    size=max(map(len,out),default=0)
    return H,{G for G in out if len(G)==size}

def all_families(M):
    """All cliques in the two-trace compatibility graph, including empty."""
    def visit(rest,K):
        yield K
        for i,(a,b) in enumerate(rest):
            tail=[(x,y) for x,y in rest[i+1:] if a&x and b&y]
            yield from visit(tail,K|{(a,b)})
    return list(visit([(x,y) for x,y in M if x and y],frozenset()))

@lru_cache(None)
def projections(s,r):
    """All intersecting upward closed systems on the available low levels.
    Each extends to a maximal table by rejecting all smaller sets, then
    taking exactly the complementary choices on the high side."""
    out=set()
    n=2*s-1
    keep=range(s-min(s,r),s)
    for X in maximal(n):
        out.add(frozenset(x for x in X if x.bit_count() in keep))
    return [(X,{x for x in X if not any(y!=x and subset(y,x) for y in X)})
            for X in out]

def precise_counts(K,s,r):
    """Counts by number of additions, computed in the (1+z)^k basis."""
    from collections import Counter
    n=min(s,r)
    available=groups(s,r)
    left=(1<<(2*s-1))-1
    right=(1<<(2*r-1))-1
    u0={a for a,b in K if a.bit_count()<s}
    v0={b for a,b in K if a.bit_count()<s}
    l0={a^left for a,b in K if a.bit_count()>=s}
    r0={b^right for a,b in K if a.bit_count()>=s}
    low=[sum(a.bit_count()==s-i-1 for a,b in K) for i in range(n)]
    high=len(K)-sum(low)
    total=Counter()
    for X,U in projections(s,r):
        if not u0<=X or X&l0:
            continue
        for Y,V in projections(r,s):
            if not v0<=Y or Y&r0:
                continue
            free_high=-high
            card=Counter({0:1})
            for i,(L,R) in enumerate(available):
                x,y=len(X.intersection(L)),len(Y.intersection(R))
                if bool(x)!=bool(y):
                    card.clear()
                    break
                free_high+=(len(L)-x)*(len(R)-y)
                h=len((U-u0).intersection(L))
                j=len((V-v0).intersection(R))
                nxt=Counter()
                for c,d in product(range(h+1),range(j+1)):
                    exponent=(x-c)*(y-d)-low[i]
                    assert exponent>=0
                    weight=(-1)**(c+d)*comb(h,c)*comb(j,d)
                    for k,t in card.items():
                        nxt[k+exponent]+=weight*t
                card=nxt
            for k,t in card.items():
                assert free_high>=0
                total[k+free_high]+=t
    return {a:v for a in range(max(total)+1)
            if (v:=sum(w*comb(k,a) for k,w in total.items()))}

def check_general():
    from collections import Counter
    tiny=sample=0
    for s,r in ((1,1),(1,2),(2,1),(1,3),(3,1),(2,2)):
        families=all_families(middle(s,r))
        for K in families:
            tiny+=1
            H,edge=escape_list(K,s,r)
            actual=[F for F in families if K<=F]
            assert precise_counts(K,s,r)==Counter(len(F)-len(K) for F in actual)
            assert [F for F in actual if len(F)>=len(H)]==[H]
            outside=[F for F in actual if not F<=H]
            size=max(map(len,outside),default=0)
            assert {F for F in outside if len(F)==size}==edge
            gap=len(H)-size if size else len(H)-len(K)
            for t in range(gap+1):
                assert sum(len(F)==len(H)-t for F in actual)==(
                    comb(len(H)-len(K),t)+(len(edge) if t==gap else 0))
    for s,r in ((2,3),(3,2),(3,3)):
        M=list(middle(s,r))
        product_tables={frozenset((x,y) for x,y in M if x in L and y in R)
                        for L in maximal(2*s-1) for R in maximal(2*r-1)}
        probes={frozenset()}
        # Deterministic samples from recognizably different families.
        tables=sorted(product_tables,key=lambda F:(len(F),sorted(F)))
        for i in range(0,len(tables),max(len(tables)//20,1)):
            F=tables[i]
            pairs=sorted(F)
            probes.update((F, frozenset(pairs[::7]), frozenset(pairs[:3]),
                           frozenset(pairs[-3:]), frozenset(pairs[2:4])))
        for K in probes:
            sample+=1
            H,edge=escape_list(K,s,r)
            actual=[F for F in product_tables if K<=F]
            assert [F for F in actual if len(F)>=len(H)]==[H]
            outside=[F for F in actual if not F<=H]
            size=max(map(len,outside),default=0)
            assert {F for F in outside if len(F)==size}==edge
    # Deeper changes, with and without a previously forced second layer.
    low=[a for a in traces(7,3) if a&1]
    K=frozenset(product(low,low))
    H,edge=escape_list(K,4,4)
    assert (len(H),len(edge),len(next(iter(edge))))==(1116,36,1076)
    H,edge=escape_list(K|{(3,3)},4,4)
    assert (len(H),len(edge),len(next(iter(edge))))==(1076,10,1057)
    return tiny,sample

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    tiny,sample=check_general()
    print(f'General case: {tiny} exhaustive prescriptions with all sizes, {sample} other prescriptions and two deep examples.')
    tup=arithmetic()
    products,witnesses,small=check_examples()
    assert len(maximal(3))==4 and len(maximal(5))==81
    print(f'PASS: {tup} scalar cases, {witnesses} modifications, '
          f'{products} projection products in {small} exhaustive parameter cases.')
