"""Independent finite checks for chains.pdf and solve.py. Standard library only."""
from fractions import Fraction
from math import comb
from itertools import combinations
from collections import Counter
from solve import solve, profiles
import sys


def require(ok, *msg):
    if not ok:
        raise ArithmeticError(msg)


def choose(n,r):
    return comb(n,r) if 0<=r<=n else 0


def test_arithmetic(limit):
    tests=law=0
    for n in range(1,limit+1):
        for R in range(1,n+1):
            for t in range(1,R+1):
                for h in profiles(n,R,t,range(1,R+1)):
                    if not h.index:
                        require(not h.size and not any(h.counts),'empty row')
                        continue
                    full=h.index<0
                    w,z=h.block,n-h.block
                    u=R-h.threshold
                    rows=[]
                    totals=[]
                    for i,recorded in enumerate(reversed((h.size,*h.counts))):
                        row=[choose(z,l)*choose(w,i-l) for l in range(u+1)]
                        total=sum(row)
                        require(total==recorded and total>0,'total',n,R,t,i,h)
                        tests+=1
                        if not full:
                            require(w==t+2*(h.index-1) and h.threshold==t+h.index-1,'index')
                        if t==1 and n>=2*R:
                            rows.append(row)
                            totals.append(total)
                            if i:
                                old=rows[-2]
                                prev=totals[-2]
                                a=c=0
                                for x,y in zip(old,row):
                                    a+=x
                                    c+=y
                                    # Stochastic inequalities L_(i-1) <= L_i <= L_(i-1)+1.
                                    require((a-x)*total<=c*prev<=a*total,'coupling',n,R,h,i)
                                require(i*total==(n-i+1)*prev-(z-u)*old[-1],'degree count')
                                if i>=2:
                                    require(prev**2>total*totals[-3],'concavity')
                                law+=1
    print('Candidate counts compared directly:',tests)
    print('Adjacent-rank probability laws:',law)
    for n,R,k,score,idx,count in [(22,10,2,19448,[9],26334),(27,12,2,293930,[10,11],2516085)]:
        best,w=solve(n,R,1,1,{k:1})
        require(best==score and [a.index for a in w]==idx and
                sum(comb(n,a.block) for a in w)==count,'sample',n)
    require(19448+comb(22,13)+comb(22,14)==836638,'Sperner value')
    val,rows=solve(22,10,4,1,{1:Fraction(2,5),5:Fraction(1,2)})
    require(val==Fraction(8008,5) and [h.index for h in rows]==[6],'mixed prices')
    print('Ties, labelled counts, unequal prices and sample nonuniform sizes passed.')


def bits(S):
    while S:
        a=S & -S
        yield a.bit_length()-1
        S-=a


def maximal_domains(n,s):
    # Vertices are all sets of size <=s. Cliques are the s-union families.
    # A maximal clique contains every subset of each of its members.
    V=[x for x in range(1<<n) if x.bit_count()<=s]
    adj={x:sum(1<<y for y in V if x!=y and (x|y).bit_count()<=s) for x in V}
    def visit(C,P,X):
        if not P:
            if not X:
                yield C
            return
        u=max(bits(P|X),key=lambda i:(P&adj[i]).bit_count())
        for p in bits(P&~adj[u]):
            yield from visit(C|(1<<p),P&adj[p],X&adj[p])
            P^=1<<p
            X|=1<<p
    yield from visit(0,sum(1<<x for x in V),0)


def width_factory(n,k):
    # Independent matching computation in 2^[n] x [k].
    N=k*(1<<n)
    above=[0]*N
    below=[0]*N
    for i in range(N):
        A,h=divmod(i,k)
        for j in range(i+1,N):
            B,g=divmod(j,k)
            if h<=g and (A&B)==A:
                above[i]|=1<<j
                below[j]|=1<<i

    def matching(P):
        # Dilworth via maximum matching in the strict order.
        mates=[-1]*N
        def extend(i):
            nonlocal seen
            neighbours=above[i]&P
            while neighbours&~seen:
                q=neighbours&~seen
                low=q&-q
                j=low.bit_length()-1
                seen|=low
                if mates[j]<0 or extend(mates[j]):
                    mates[j]=i
                    return 1
            return 0
        w=P.bit_count()
        for i in reversed(list(bits(P))):
            seen=0
            w-=extend(i)
        return w

    def width(D,forced=None):
        P=sum(((1<<k)-1)<<(x*k) for x in bits(D))
        if forced is None:
            return matching(P)
        X,h=forced
        z=X*k+h
        return 1+matching(P&~(above[z]|below[z]|(1<<z)))
    return width


def test_maxima(n):
    R,k=3,2
    g,opt=solve(n,R,1,1,{k:1})
    target=int(g+comb(n,1)+comb(n,2))
    width=width_factory(n,k)
    freq=Counter()
    ext=[]
    deficit=0
    for D in maximal_domains(n,2*R-1):
        w=width(D)
        freq[w]+=1
        require(w<=target,'larger width',n,w,D)
        if w==target:
            ext.append(D)
    expected={}
    for h in opt:
        for B in combinations(range(n),h.block):
            K=sum(1<<b for b in B)
            H={X for X in range(1<<n) if X.bit_count()==R and
               (X&K).bit_count()>=h.threshold}
            F=H|{X for X in range(1<<n) if X.bit_count()==2 or
                 (X.bit_count()==1 and not any(X&A for A in H))}
            D=sum(1<<X for X in range(1<<n) if X.bit_count()<R or X in H)
            require(len(F)==target and D not in expected,'construction',D)
            require(all((X|Y).bit_count()<=2*R-1 for X in F for Y in F),'union')
            require(not any(Y&Z==Y for Y in F if Y.bit_count()==1 for Z in H),'chain')
            expected[D]=F
    require(len(ext)==len(expected) and set(ext)==set(expected),'domains',n,len(ext))
    # A different maximum in an extremal domain uses some excluded set.
    # Reject it by forcing every possible lift of that set into the antichain.
    for D in ext:
        for X in set(bits(D))-expected[D]:
            for h in range(k):
                require(width(D,(X,h))<target,'alternative maximum',D,X,h)
                deficit+=1
    print(f'n={n}, R=3, k=2. Maximal domains {sum(freq.values()):,}, width {target}, '
          f'labelled optima {len(ext)}, forced exclusions {deficit}.')


if __name__=='__main__':
    require(sys.argv[1:] in ([],['quick']),'usage: python check_chains.py [quick]')
    quick=len(sys.argv)>1
    test_arithmetic(20 if quick else 42)
    test_maxima(6)
    if not quick:
        test_maxima(7)
    print('All exact checks passed.')
