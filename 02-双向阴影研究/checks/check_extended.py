"""Verify compressed strictly positive certificates by integer arithmetic.

Place check_linear.py and extended-m*.json.gz in this directory.
Python >= 3.10. No numerical packages are needed.
"""
from pathlib import Path
import gzip,json,sys
from math import comb
from check_linear import counts,target,tests

def file_for(m):
    suffix="jsonl" if m>=14 else "json"
    return Path(__file__).with_name(f"extended-m{m}.{suffix}.gz")

def require(b,msg):
    if not b:
        raise ValueError(msg)

def verify(m):
    n=1<<m
    with gzip.open(file_for(m),"rt",encoding="ascii") as f:
        if m<14:
            rank,D,edges,certs=json.load(f)
        else:
            rank,D,edges=json.loads(f.readline())
            def records():
                with gzip.open(file_for(m),"rb") as stream:
                    next(stream)
                    for line in stream:
                        yield json.loads(line)
            certs=records()
    require(rank==m and type(rank) is int and type(D) is int and D>0,"bad rank or denominator")
    reverse=[int(format(x, f"0{m}b")[::-1],2) for x in range(n)]
    seen={}
    balance=[0]*n
    loads=[0]*m
    for s,i,v in edges:
        require(all(type(z) is int for z in (s,i,v)) and 0<s<n and
                0<=i<m and (s>>i)&1 and v>0 and (s,i) not in seen,"bad deletion edge")
        seen[s,i]=v
        balance[s]+=v
        balance[s^(1<<i)]-=v
        loads[i]+=v
    require(loads==[D]*m,"wrong one-position totals")
    for (s,i),v in seen.items():
        require(seen.get((reverse[s],m-1-i))==v,"reflection of flow fails")
    base=counts(m,0,0)
    require(all(balance[s]*sum(base)==2*D*base[s] for s in range(1,n)),"base law mismatch")
    pending=set(tests(m))
    total=changed=0
    # Check the two depth orders separately, including the high-walk counts.
    for k,l,b,exc in certs:
        require(all(type(z) is int for z in (k,l,b)) and k>=l and b>0,"invalid record")
        for a,c,v in exc:
            require(all(type(z) is int for z in (a,c,v)) and 0<a<c<n and
                    not (a&c) and v>0 and v!=b,"bad exception")
        extra={(a,c):v for a,c,v in exc}
        require(len(exc)==len(extra),"repeated exception")
        for flip in range(1+int(k!=l)):
            left,right=(l,k) if flip else (k,l)
            require((left,right) in pending, "missing or duplicate depth")
            pending.remove((left,right))
            diff=target(m,left,right,D,edges)
            F=((1<<left)-1)|(n-(1<<(m-right)))
            if flip:
                overrides={tuple(sorted((reverse[a],reverse[c]))):v for (a,c),v in extra.items()}
            else:
                overrides=extra.copy()
            changed+=len(overrides)
            for s in range(1,n):
                a=(s-1)&s
                while a:
                    c=s^a
                    if a<c and (not (a&F) or not (c&F) or s&F==F):
                        v=overrides.pop((a,c),b)
                        diff[s]-=v
                        diff[a]+=v
                        diff[c]+=v
                        total+=1
                    a=(a-1)&s
            require(not overrides,"override on forbidden pair")
            require(not any(diff[1:]),"coefficient identity failed")
    require(not pending,"missing depth pair")
    counts.cache_clear()
    print(f"m={m}, {len(edges)} edges, {len(tests(m))} ordered depth pairs, "
          f"{total} positive coefficients incl. {changed} explicit overrides.",flush=True)

if __name__=="__main__":
    cases=[int(x) for x in sys.argv[1:]] or [10,11,12,13,14]
    require(bool(cases),"no certificates found")
    for m in cases:
        verify(m)
    print("PASS. All common weights and all coefficient identities checked over integers.")
