"""Rational arithmetic for the stated root and representative activity scales."""
from fractions import Fraction as F
from math import factorial


def exp_negative(x):
    # Only 0 <= x <= 1 is used. Alternating Taylor truncations enclose e^(-x).
    assert 0 <= x <= 1
    upper = sum((-x)**i / factorial(i) for i in range(31))
    return upper - x**31 / factorial(31), upper


def log5():
    # log(5) = 2 atanh(2/3), positive terms and a geometric remainder.
    z = F(2, 3)
    lower = 2 * sum(z**(2*i+1) / (2*i+1) for i in range(91))
    return lower, lower + 2*z**183 / (183 * (1 - z*z))


def sign_interval(t):
    a,b = exp_negative(t/5)
    x,y = log5()
    return 10**24 * (t*a-y), 10**24 * (t*b-x)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Do not use -O')
    low = F('2.84053224172356047116')
    high = F('2.84053224172356047117')
    assert high - low == F(1,10**20)
    # e <= 1 + 1 + 1/2 + (1/6)/(1-1/4) < low.
    assert 2 + F(1,2) + F(1,6)/(1-F(1,4)) < low < high < 5
    a,b = sign_interval(low)
    c,d = sign_interval(high)
    assert -951 < a <= b < -950 < 0 < 1496 < c <= d < 1497
    print('Rational certificate for 10^24 * (x exp(-x/5) - log 5):')
    print('x=2.84053224172356047116: (-951,-950)')
    print('x=2.84053224172356047117: (1496,1497)')
    u0 = exp_negative(high/5)[0]
    u1 = exp_negative(low/5)[1]
    assert F('0.566597304826765') < u0 < u1 < F('0.566597304826766')
    print('At the smaller root: ell=0.2 and 0.566597304826765 < u < 0.566597304826766')
    # Propagate rational intervals without rounding intermediate values.
    b0,b1 = log5()
    a0,a1 = low/5,high/5
    q0,q1 = a0*b0,a1*b1
    w0,w1 = 1-q1,1-q0
    assert 0 < a0 < a1 < 1 < b0 < b1 and 0 < w0 < w1 < 1
    H0 = b0*(b0-a1*a1+3*a0*(b0-1))/(2*w1) + q0/2 + 4*low/5
    H1 = b1*(b1-a0*a0+3*a1*(b1-1))/(2*w0) + q1/2 + 4*high/5
    k0,k1 = (b0/high)*(1-a1)/w1,(b1/low)*(1-a0)/w0
    def enclose(name,lower,upper,left,right):
        assert F(left) < lower <= upper < F(right)
        print(f'{left} < {name} < {right}')
    enclose('H',H0,H1,'24.57287504164','24.57287504165')
    enclose('kappa',k0,k1,'2.85649114089','2.85649114090')
    enclose('h_star',H0/k1,H1/k0,'8.60246849354','8.60246849355')
    enclose('(1-q) H',w0*H0,w1*H1,'2.10510767649','2.10510767650')
    enclose('rate at h=0',a0*w0*H0*H0/4,a1*w1*H1*H1/4,'7.34683040405','7.34683040406')
    print('PASS: enclosing intervals evaluated only with integer fractions.')
