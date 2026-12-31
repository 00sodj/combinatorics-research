"""Check that the full-rank transcripts cover all required pivot pairs."""
import re
from pathlib import Path
from itertools import product
ROOT=Path(__file__).resolve().parent

def process(text):
    ranks={}
    stats={}
    for group in re.finditer(r'(^m=\d+ p=.*?)(?=^(?:m=\d+ p=|PASS m=)|\Z)',text,re.M|re.S):
        rec=group[1]
        m,p,q=map(int,re.match(r'm=(\d+) p=(\d+) q=(\d+)',rec).groups())
        tests={int(a):int(b) for a,b in re.findall(r'try=(\d+)\((\d+)\)',rec)}
        outcome=re.findall(r'(single|choices)=([\d,]+)',rec)
        assert len(outcome)==1,rec
        name,nums=outcome[0]
        marks=tuple(map(int,nums.split(',')))
        assert len(set(marks))==len(marks)==1+(name=='choices')
        assert all(p<=s<=q for s in marks)
        if name=='choices':
            s,t=marks
            matches=re.findall(r'row (\d+) \((\d+),(\d+)\) \+ (\d+) \((\d+),(\d+)\) multipliers (\d+) (\d+)',rec)
            records=[tuple(map(int,z)) for z in matches if int(z[0])==s and int(z[3])==t]
            L={z[1:3] for z in records}
            R={z[4:6] for z in records}
            assert len(L)==tests[s] and len(R)==tests[t],rec
            assert all(0<k+l<m and k<q and l<=m-p for k,l in L|R)
            assert set(product(L,R))=={(z[1:3],z[4:6]) for z in records}
            assert all(min(z[-2:])>0 and sum(z[-2:])<=7 for z in records)
        bucket=ranks.setdefault(m,{})
        assert (p,q) not in bucket
        bucket[p,q]=marks
    for summary in re.findall(r'^PASS m=.*$',text,re.M):
        keys='m pivot_pairs uncertified paired direct attempts verified_flows joint_attempts'
        nums=[int(re.search(r'(?:^| )'+key+r'=(\d+)',summary)[1]) for key in keys.split()]
        m,n,miss,two,d,a,v,j=nums
        expected={(p,q) for p in range(2,m) for q in range(p+1,m) if p+q<=m+1}
        bucket=ranks.setdefault(m,{})
        assert set(bucket)==expected and n==len(expected)==(m-2)**2//4 and miss==0
        assert two==sum(len(marks)==2 for marks in bucket.values())
        assert a>=v>=0 and 0<=j<=a and m not in stats
        stats[m]=m,n,two,d,a,v
    assert set(ranks)==set(stats)==set(range(1,max(stats)+1))
    return stats,ranks

def compare(log,stats,ranks):
    rows={}
    for line in log.splitlines():
        hit=re.search(r'm=(\d+) p=(\d+) q=(\d+)\.\.(\d+):\s+([\d/ ]+?)\s{2,}',line)
        if hit:
            m,p,q,end=map(int,hit.groups()[:4])
            choices=hit[5].split()
            assert len(choices)==end-q+1
            b=rows.setdefault(m,{})
            for j,s in enumerate(choices):
                b[p,q+j]=tuple(map(int,s.split('/')))
    assert set(rows)==set(range(4,17))
    assert all(rows[m]==ranks[m] for m in rows)
    lines=re.findall(r'PASS m=(\d+) pivot pairs=(\d+), two choices=(\d+), direct=(\d+), flow attempts=(\d+)',log)
    assert len(lines)==16
    for a in lines:
        assert tuple(map(int,a))==stats[int(a[0])][:5]

if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    stats,ranks=process((ROOT/'native-check.txt').read_text(encoding='utf-8-sig'))
    compare((ROOT/'sign-run.txt').read_text(encoding='utf-8-sig'),stats,ranks)
    print('PASS: transcript coverage through rank',max(stats),'pivots',sum(len(z) for z in ranks.values()))
    print('The Python and C transcripts agree through rank 16. This log check does not rerun either flow search.')
