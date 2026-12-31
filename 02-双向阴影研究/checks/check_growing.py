"""Exact assembly check for growing-deficit.tex, independent of floating point.
Tests the implication in Section 3 by evaluating both sides on the same cuts.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from check_deficit import walks, increasing, full_gap

if not __debug__:
    raise SystemExit("Enable assertions.")


def prefix(v):
    return (1<<v)-1


@lru_cache(None)
def bridge(m):
    return Counter((s,z) for s,_,z in walks(m))


def regimes():
    for L in range(1,501):
        # Integer comparison with m>=110 L^(3/2); round upwards exactly.
        from math import isqrt
        m=isqrt(12100*L**3-1)+1
        assert (m-1)**2 < 12100*L**3 <= m*m
        # Both claims are monotone in m after cancellation.
        assert m+1 >= 36*L
        q=(9*L-1)//4
        assert m-q+1 >= L and (m-q+1)**2 >= (72*L)**2*q
        assert (4*L**2 < m) == (L <= 756)
    print("Regime comparisons passed for 1 <= ell <= 500.")


def kernel(m):
    cuts = []
    for i in range(m+1):
        for h in range(m+1):
            data = Counter()
            for (s,z),n in bridge(m).items():
                r = min(u for u in z if u>=i)
                v = max(u for u in z if u<=m-h)
                a = prefix(r) | (prefix(m)^prefix(v))
                data[s,a,r,v] += n
            cuts.append(list(data.items()))
    return cuts


def run(m,f,cuts):
    full=prefix(m)
    L=((1 << (m-1))-sum(f)).bit_length()
    p=max((s&-s).bit_length() for s in range(1 << m) if f[s])
    q=min(s.bit_length() for s in range(1 << m) if f[s])
    if q==p or m-q+1<L:
        return (0,0,0)
    assert 1<=q-p<=L
    b={}
    gamma=Q(sum(n*f[s] for (s,z),n in bridge(m).items()), comb(2*m,m))
    for r in reversed(range(p,q)):
        b[r]=b.get(r+1,Q(0))
        for t in range(1,r+1):
            mass=overlap=0
            for (s,z),n in bridge(r).items():
                if z[-2]<t:
                    mass += n
                    overlap += n*f[s | (full^prefix(r))]*f[s^full]
            b[r]=max(b[r],Q(overlap,mass))
    alpha=Q(L,m-p+1)
    tails={v:min(gamma,alpha*b[v]) for v in range(p,q)}
    tails[p-1],tails[q]=gamma,Q(0)
    u={s:tails[s-1]-tails[s] for s in range(p,q+1)}
    assert min(u.values())>=0 and sum(u.values())==gamma
    ok=True
    verified=0
    for data in cuts:
        gain=regional=0
        A=Counter()
        Z=Counter()
        for (s,a,r,v),n in data:
            jump=f[s|a]-f[s]
            gain+=n*jump
            A[a]+=n
            if r<p<=v<q:
                Z[v]+=n
                regional+=n*jump
        rhs=sum(Z[v]*b[v] for v in range(p,q))
        assert (regional*72*(m-p))**2*q >= (rhs*(m-q+1))**2
        if regional >= alpha*rhs:
            cost=sum(n*sum(u[j] for j in u if a&(1<<(j-1))) for a,n in A.items())
            assert gain >= cost
            verified+=1
        else:
            ok=False
    return 1,verified,int(ok)


def main():
    totals=[0,0,0]
    for m in range(2,9):
        fs=increasing(m) if m<=5 else (
            full_gap(m,p,q) for p in range(2,m-1) for q in range(p+1,m))
        cuts=kernel(m)
        for f in fs:
            totals=[a+b for a,b in zip(totals,run(m,f,cuts))]
    print("Eligible rules, individual cut implications, rules passing (3) on all cuts:",totals)
    assert min(totals)>0
    regimes()
    print("PASS")


if __name__ == "__main__":
    main()
