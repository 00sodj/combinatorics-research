"""Independent high-precision stress checks for the two cyclic supplements.

This script is an audit tool. The proofs use the exhaustive integer
certificates described in the papers and do not rely on sampling here.
Run "python audit_contacts.py prepare", compile audit_eval.cpp with the
same toolchain as verify_four.cpp, then run "python audit_contacts.py".
"""
from decimal import Decimal as D, getcontext
from pathlib import Path
import inspect
from random import Random
import subprocess
import sys
import verify_unique as vu
import verify_profile as vp
import verify_course as vc

getcontext().prec = 245
HERE = Path(__file__).resolve().parent
CGRID = 2**41
TOL = D("1e-65")
N = 4  # truncate after q^N. Set to 10 for the order-seven jet audit.


def require(p, data):
    if not p:
        raise ArithmeticError(data)


class Series:
    """Formal scalar series, including division at removable singularities."""
    def __init__(self, x):
        if isinstance(x, Series):
            self.c = x.c
        elif isinstance(x, (list,tuple)):
            self.c = ([D(v) for v in x]+[D(0)]*(N+1))[:N+1]
        else:
            self.c = [D(x)]+[D(0)]*N

    def __neg__(self):
        return Series([-a for a in self.c])

    def __add__(self, other):
        if not isinstance(other, Series):
            other = Series(other)
        return Series([x+y for x,y in zip(self.c,other.c)])

    __radd__ = __add__

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return (-self)+other

    def __mul__(self, other):
        if not isinstance(other, Series):
            return Series([x*other for x in self.c])
        out = [D(0)]*(N+1)
        for i,a in enumerate(self.c):
            if a:
                for j,b in enumerate(other.c[:N+1-i]):
                    out[i+j] += a*b
        return Series(out)

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = Series(other).c
        m = next(i for i,t in enumerate(b) if t)
        require(all(abs(x)<TOL for x in self.c[:m]),"removable factor")
        a,b = self.c[m:],b[m:]
        y = []
        for i,t in enumerate(a):
            y.append((t-sum(y[j]*b[i-j] for j in range(i)))/b[0])
        return Series(y)

    def exp(self):
        # Expand the exponential of a polynomial without a chain-rule recurrence.
        y = self-self.c[0]
        v = total = Series(1)
        for i in range(1,N+1):
            v = v*y/i
            total += v
        return total*self.c[0].exp()

    def log(self):
        y = 1-self/self.c[0]
        total = Series(self.c[0].ln())
        v = Series(1)
        for i in range(1,N+1):
            v = v*y
            total -= v/i
        return total

    def sqrt(self):
        return (self.log()/2).exp()


def system(n,mode,m,x):
    """Use the original probability powers and gradients, no divided moments."""
    L,z,*ys,p = x
    if mode==3:
        R = (p-1)*(p+1)/125
        u,d = R-1,R*z/p
    elif mode==2:
        d = p
        c = 4*z-1
        u = ((1+c*(1-d*d)).sqrt()-1)/c
        R = 1+u
    else:
        u = p
        R,d = 1+u,((1-p)*(1-p)-4*z*p*p).sqrt()
    T,V = (1-u+d)/2,(1-u-d)/2
    y = [Series(0)]+ys
    y.insert(m,Series(1))
    a = [(-L*j).exp() for j in y]
    Z = sum(a)
    P = [j/Z for j in a]
    lp = [j.log() for j in P]
    A = sum((R*j).exp() for j in lp)
    B = [(T*lp[i]+V*lp[(i+1)%n]).exp() for i in range(n)]
    Q = [(u*j).exp()/A for j in lp]
    g = [R*Q[i]-2+A*(T*B[i]+V*B[i-1])/P[i] for i in range(n)]
    if mode==3:
        return [g[0]/L,(g[0]-g[2])/(L*R),(g[1]-g[3])/(L*R),sum(g)/(L*R)]
    return [g[i]*Q[i]/(u*u*L) for i in range(n)]


def samples(n, mode):
    """Named extremal inputs, ties, near-singular points and deterministic samples."""
    rng = Random(107881+371*n+mode)
    if n==3:
        r = [('0.70','0.78'),('-1','0'),('0','0.28'),('0','0.56')]
        Lmax = '12'
    else:
        r = [('1.001','1.009'),('-0.95','0.30'),('-0.9583992','-0.9543352'),
             ('0','0.40'),('1','2.7')]
        Lmax = '7'
        if mode==3:r[0]=('21.55','22.25')
    grid = CGRID if n==4 and mode!=1 else vu.S
    def cv(x):
        return int(D(x)*grid)
    lo,hi = map(cv,r[0])
    a,b = map(cv,r[mode+1])
    for L,w,t,v,p in [(0,lo,0,0,a),(0,hi,grid,grid,b),
                      (0,(lo+hi)//2,grid//3,grid//2,(a+b)//2),
                      (cv(Lmax),lo,grid,0,a),(cv(Lmax),hi,0,grid,b),
                      (grid,lo,grid//2,grid//2,a),(grid,hi,0,0,b)]:
        yield [L,w,t]+([v] if n==4 else [])+[p]
    if a<=0<=b:
        for p in (0,1,-1):
            if not a<=p<=b:
                continue
            for L in (0,grid):
                yield [L,(lo+hi)//2,grid//4]+([grid] if n==4 else [])+[p]
    if mode==3:
        for p in (a+1,cv('2.49'),cv('2.593685'),cv('2.7')):
            yield [cv('2.24'),cv('22.05'),grid//2,0,p]
    for _ in range(6):
        yield ([rng.randint(1,cv(Lmax)),rng.randint(lo,hi)]
               +[rng.randint(0,grid) for _ in range(n-2)]+[rng.randint(a,b)])


def prepare():
    # Preserve the original algebra and interval operations. Skip early
    # rejection of nonroots to expose the Jacobian at arbitrary test points.
    src = (HERE/'verify_four.cpp').read_text(encoding='utf-8')
    src = src[:src.index('// Check extra inequalities')]
    lines = []
    for s in src.splitlines():
        if ('return true;' in s and ('R*L*z' in s or 'R*expi(-u*L)' in s or
                                     'out.f[i].nonzero()' in s)):
            continue
        lines.append(s)
    rows = []
    for mode in (0,2,3):
        for m in (1,2,3):
            for i,pt in enumerate(samples(4,mode)):
                rows.append('{'+','.join(map(str,[mode,m]+pt))+'}')
    lines.append("ll samples[][7]={"+",\n".join(rows)+"};")
    lines.append(r"""
int main(){
    init();
    for(auto& row:samples){
        mode=(int)row[0]; pos=(int)row[1];
        Box b; Eval e; bad=false;
        for(int i=0;i<5;i++)b.x[i]=I(row[2+i]);
        bool stop=calc<true>(b,e);
        check(!stop && !bad,"unexpected stop");
        for(int i=0;i<4;i++){
            printf("%lld %lld",e.f[i].a,e.f[i].b);
            for(int j=0;j<5;j++)printf(" %lld %lld",e.J[i][j].a,e.J[i][j].b);
            printf("\n");
        }
    }
    return 0;
}
""")
    (HERE/'audit_eval.cpp').write_text('\n'.join(lines),encoding='utf-8')
    print(len(rows),'C++ points')


def compare(ref,lo,hi,grid,tag):
    v = ref*grid
    require(lo-TOL*grid<=v<=hi+TOL*grid,(tag,lo,hi,ref))


def audit_rows():
    global N
    N=4
    scope=vars(vu).copy()
    exec(inspect.getsource(vu.evaluate).replace("if fi.l>0 or fi.h<0:", "if False:"),scope)
    exe = HERE/('audit_eval.exe' if sys.platform=='win32' else 'audit_eval')
    rows=iter(subprocess.check_output([str(exe)]).decode('ascii').splitlines())
    for n in (3,4):
        count=checks=0
        grid = vu.S if n==3 else CGRID
        for mode in ([0,1,2] if n==3 else [0,2,3]):
            for m in ([2] if n==3 else [1,2,3]):
                for p in samples(n,mode):
                    if n==4:
                        a=[list(map(int,next(rows).split())) for _ in range(n)]
                    else:
                        val,J=scope['evaluate']([vu.I(v) for v in p],mode,True)
                        require(val is not None and val is not False,'valid test input')
                        a=[[k for t in [v]+w for k in (t.l,t.h)] for v,w in zip(val,J)]
                    # A common shift moves every removable denominator off zero.
                    # Subtract two directional derivatives to isolate a column.
                    x=[D(v)/grid for v in p]
                    def ev(j):
                        return system(n,mode,m,[Series([v,1+int(i==j)]) for i,v in enumerate(x)])
                    raw=ev(-1)
                    for j in range(-1,n+1):
                        col=raw if j<0 else ev(j)
                        for i in range(n):
                            ref=raw[i].c[0] if j<0 else col[i].c[1]-raw[i].c[1]
                            compare(ref,*a[i][2*(j+1):2*(j+2)],grid,(n,mode,m,p,'row',i,j))
                            checks+=1
                    count+=1
        print(n,"entries:",count,"points and",checks,"value and Jacobian checks",flush=True)
    require(next(rows,None) is None,"C++ sample alignment")


def audit_jets():
    global N
    N=10
    for n in (3,4):
        count=checks=0
        for mode in ([0,1,2] if n==3 else [0,1,2,3]):
            vc.mode=mode
            scale = CGRID if n==4 and mode!=1 else vu.S
            rng = Random(29021+n*19+mode)
            for p in samples(n,mode):
                getcontext().prec = 540 if n==3 and mode in (0,1) and abs(p[-1])==1 else 245
                coeffs = [[D(v)/scale,D(rng.randint(1,6))/8]
                          +[D(rng.randint(-7,7))/8 for _ in range(6)] for v in p]
                x=[vp.Jet([vu.I(int(v*vu.S)) for v in row]) for row in coeffs]
                vals=vp.equations(x,mode) if n==3 else vc.equations(x)
                ref=system(n,mode,2,[Series(c) for c in coeffs])
                for i in range(n):
                    for j,t in enumerate(vals[i]):
                        compare(ref[i].c[j],t.l,t.h,vu.S,(n,mode,p,'jet',i,j))
                        checks+=1
                count+=1
        print(n,'entries:',count,'points and',checks,'Taylor coefficient checks',flush=True)


if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='prepare':
        prepare()
    else:
        audit_rows()
        audit_jets()
