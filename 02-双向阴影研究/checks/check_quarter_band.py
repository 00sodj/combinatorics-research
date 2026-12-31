"""Exact finite computations for A quarter of the rank at either axis."""
from math import comb
from functools import lru_cache
if not __debug__:
    raise SystemExit('Remove -O.')

@lru_cache(None)
def B(m):
    return comb(2*m,m)

def mul(p, a, b=1):
    # Polynomial coefficients are listed from constant term to leading term.
    q = [0]*(len(p)+1)
    for i,c in enumerate(p):
        q[i] += a*c
        q[i+1] += b*c
    return q

def add(p,q,a=1):
    assert len(p)==len(q)
    for i,c in enumerate(q):
        p[i] += a*c
    return p

def prod_linear(c, factors):
    p = [c]
    for a,b in factors:
        p = mul(p,a,b)
    return p

def ratio_polys(s,t,M):
    # m = M+x, k = m/4. The inequality r_{t,s} <= 2
    # is obtained by clearing positive factors.
    V = M-t+1
    left = [(4*V-M,3)]
    right = [(4*V-4*s,4)]
    for j in range(V-s+1,V+1):
        left.append((2*j-1,2))
        right.append((2*j,2))
    for j in range(V+1,M+1):
        left += [(4*j-M,3),(4*j+M,5)]
        right += [(4*j,4)]*2
    return add(prod_linear(2*B(s),right),prod_linear(4**s,left),-1)

@lru_cache(None)
def upsets(n):
    if not n:
        return (0,1)
    return tuple(x | (y << (1 << (n-1))) for x in upsets(n-1)
                 for y in upsets(n-1) if not x & ~y)

@lru_cache(None)
def walks(s,n):
    # Walk backwards through last 2t-1 steps from zero; bit 0 marks
    # a negative sign at distance s from the right (position m-s+1).
    t=s+n-1
    cur={(0,0):1}
    for i in range(1,2*t):
        nxt={}
        for (x,h),mass in cur.items():
            for z in (h-1,h+1):
                y=x
                if z<0 and i%2 and i>=2*s-1:
                    y |= 1 << ((i+1)//2-s)
                nxt[y,z] = nxt.get((y,z),0)+mass
        cur=nxt
    assert sum(cur.values()) == 1 << (2*t-1)
    return tuple((x,(h+2*t-1)//2,mass) for (x,h),mass in cur.items() if x)

def upper_words(s,n,M):
    # Compare nu_{m/4,0}(H) <= 2 mu(P_s and H) for m=M+x by clearing
    # 4**b*(2m)_d with b=2t-1 observed reversed steps and d=b+2s-1 steps.
    t=s+n-1
    b=2*t-1
    d=b+2*s-1
    words=[[0]*(d+1) for _ in range(1<<n)]
    polys={}
    middle={}
    for x,j,ways in walks(s,n):
        if j not in polys:
            factors = [(5*M-4*i,5) for i in range(j)] + \
                      [(3*M-4*i,3) for i in range(b-j)] + \
                      [(2*M-i,2) for i in range(b,d)]
            p=prod_linear(-1,factors)
            for h in range(1,s+1):
                a = b-j+s+h-1
                if a not in middle:
                    factors=[(M-i,1) for i in range(a)] + [(M-i,1) for i in range(d-a)]
                    middle[a]=prod_linear(1,factors)
                add(p,middle[a],2*4**b*(h*comb(2*s,s-h)//s))
            polys[j]=p
        add(words[x],polys[j],ways)
    return words

@lru_cache(None)
def supports(n):
    return tuple(tuple(i for i in range(1,1<<n) if u >> i & 1)
                 for u in upsets(n) if u and not u&1)

def test_upsets(s,n,words):
    # A monotone Boolean condition on the negative bits, vanishing at zero.
    if len(words[0])==1:
        for u in supports(n):
            assert sum(words[x][0] for x in u)>=0, (s,n,u)
        return len(supports(n))
    for u in supports(n):
        p=[0]*len(words[0])
        for x in u:
            add(p,words[x])
        assert min(p)>=0, (s,n,u,p.index(min(p)))
    return len(supports(n))

@lru_cache(None)
def C(n,j):
    return comb(n,j) if 0<=j<=n else 0

def killed(s,k,h):
    return C(2*s-1,s+h-1-k)-C(2*s-1,s+h+k)

@lru_cache(None)
def Mmass(m,s,k):
    return sum(killed(s,k,h)*C(2*m-2*s+1,m-s+1-h) for h in range(1,s+k+1))

def finite_cond(s,n,m,k):
    t=s+n-1
    b=2*t-1
    d=b+2*s-1
    words=[[0] for _ in range(1<<n)]
    coeffs = {}
    for x,j,ways in walks(s,n):
        if j not in coeffs:
            def counts(q):
                return sum(killed(s,q,h)*C(2*m-d,m-b+j-s-h+1) for h in range(1,s+q+1))
            coeffs[j]=2*counts(0)*Mmass(m,s,k)-counts(k)*B(m)
        words[x][0] += ways*coeffs[j]
    return words

def tail_cond(s,t,m,k):
    v=m-t+1
    u=v-s
    N0=C(2*v-1,v-1-k)
    L= u*B(s)*B(u)//(2*v)
    return 2*L*Mmass(m,s,k)-N0*B(m)

def boundary():
    # Long suffix and low mass estimates.
    assert 5*B(12) < 4**12
    assert 4*3*15**2*9 < 5*4*16**2*5
    assert 15**23*4**24 <= 2*16**23*B(24)
    assert 4*171*9*15**86 <= 5*5*16**86
    for k in range(11,85):
        # 9/5 * 2/3 * (2k+1) * W_{2k-1}(k)/W_{4k-1}(k).
        num = 6*(2*k+1)*C(4*k-2,k-1)*B(4*k-1)
        den = 5*B(2*k-1)*C(8*k-2,3*k-1)
        if k == 11:
            assert num*43 <= den*54 and num*4*15 <= den*5*16
        else:
            assert num*4 <= den*5
    print('boundary constants and residual word inequalities: PASS')

def finite():
    pairs = windows = tests = 0
    for m in range(22,337):
        k=max(11,(m+3)//4)
        for s in range(1,m//2+1):
            pairs+=1
            # Largest ratios over an interval occur at an endpoint.
            if min(tail_cond(s,s,m,k),tail_cond(s,m-s,m,k))>=0:
                continue
            windows+=1
            n=min(4,m-2*s+1)
            if s+n<=m-s:
                assert min(tail_cond(s,s+n,m,k),tail_cond(s,m-s,m,k))>=0,(m,s)
            tests+=test_upsets(s,n,finite_cond(s,n,m,k))
    print('22 <= m <= 336: pairs',pairs,'windows',windows,'tests',tests)

def infinite():
    count=0
    for s in range(1,24):
        assert min(ratio_polys(s,s+4,337))>=0
        count+=test_upsets(s,4,upper_words(s,4,337))
    print('m >= 337: 23 ratio polynomials and',count,'upset polynomials')

if __name__=='__main__':
    assert [len(upsets(i)) for i in range(5)] == [2,3,6,20,168]
    boundary()
    finite()
    infinite()
    m=1000
    missed=sum(min(2*k+1,m-l)*min(2*l+1,m-k)*C(2*m,m-k-l)>C(2*m,m-k+l)
               for k in range(m//4) for l in range(m//4) if k or l)
    assert missed==10057 and (m+1)**2-missed==991944
    print('m=1000: covered', (m+1)**2-missed, 'uncovered', missed)
    print('PASS: a quarter of the rank at either axis.')
