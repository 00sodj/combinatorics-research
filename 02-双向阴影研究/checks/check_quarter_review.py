"""Independent orientation and count audit for the suffix test.

The check compares forward walk recurrences with the reversed enumeration.
It is a sample audit. The full finite part is in check_quarter_band.py.
"""
from check_quarter_band import (B, C, Mmass, finite_cond, ratio_polys, upper_words,
                                tail_cond, test_upsets)
from math import prod

def forward(m,s,k,d):
    # State (height, mask) after each pair of steps. Restrict to the
    # positive first s odd signs, then read the window in forward order.
    counts={(k,0):1}
    for i in range(1,m+1):
        nxt={}
        wi=m-i+1-s
        for (h,mask),value in counts.items():
            for one in (-1,1):
                neg=2*h+one<0
                if neg and i<=s:
                    continue
                x=mask|((1<<wi) if neg and 0<=wi<d else 0)
                for two in (-1,1):
                    z=h+(one+two)//2
                    if abs(z)<=m-i:
                        nxt[z,x]=nxt.get((z,x),0)+value
        counts=nxt
    a=[counts.get((0,x),0) for x in range(1<<d)]
    assert sum(a)==Mmass(m,s,k)
    return a

def compare(m,s,k,n):
    a=forward(m,s,0,n)
    b=forward(m,s,k,n)
    w=finite_cond(s,n,m,k)
    assert [row[0] for row in w[1:]] == [2*x*sum(b)-y*B(m) for x,y in zip(a[1:],b[1:])]
    return w

def value(p,x):
    return sum(a*x**i for i,a in enumerate(p))

def main():
    count=0
    for m in range(2,20):
        for s in range(1,m//2+1):
            d=min(4,m-2*s+1)
            for k in {0,m//4,s,(m+1)//2,m}:
                compare(m,s,k,d)
                count+=1
    for m,s in [(22,9),(41,13),(46,12),(54,11),(67,7),(82,9),(100,4),(171,12)]:
        k=max(11,(m+3)//4)
        w=compare(m,s,k,4)
        test_upsets(s,4,w)
        count+=1
    print('forward vs reversed path counts:', count, 'cases')
    for s in (1,5,7,12,16,23):
        m=340
        k=m//4
        d=4
        w=compare(m,s,k,d)
        polys=upper_words(s,d,337)
        b=2*(s+d-1)-1
        e=b+2*s-1
        factor=4**b*prod(range(2*m-e+1,2*m+1))
        for x in range(1,1<<d):
            assert value(polys[x],m-337)*B(m)*C(2*m,m-k)==factor*w[x][0]
        t=s+4
        v=m-t+1
        u=v-s
        denominator = (4*u*B(s)*prod(2*j for j in range(u+1,v+1))
                       *prod((4*j)**2 for j in range(v+1,m+1)))
        assert (value(ratio_polys(s,t,337),m-337)*C(2*m,m-k)*u*B(s)*B(u)
                == denominator*tail_cond(s,t,m,k)*2*v)
    print('polynomial specialization: six windows at m=340')
    print('PASS: independent quarter-band count audit.')

if __name__=='__main__':
    main()
