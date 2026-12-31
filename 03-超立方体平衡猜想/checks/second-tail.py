"""Exact audits for second-tail.md. Run with python -B second-tail.py.

Only the Python standard library is required. No file is read or written.
The arithmetic uses integers and fractions, including all printed intervals.
"""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial


def vertices(word):
    walk = [0]
    for direction in word:
        walk.append(walk[-1] ^ (1 << direction))
    return walk


def random_order_counts(word):
    """Return P(path alive), E[missing * 1_alive] by survival tests.

    At a prefix, the prescribed next edge must be first among edges
    pointing to relevant future vertices. To test that a terminal
    neighbour remains, also require that it survived every deletion.
    Independent random orders at distinct nodes make these factors multiply.
    """
    walk = vertices(word)
    if len(set(walk)) != len(walk):
        return F(0), F(0)

    def keep(extra=None):
        if extra in walk[:-1]:
            return F(0)
        mass = F(1)
        for i, v in enumerate(walk[:-1]):
            targets = set(walk[i + 1:])
            if extra is not None:
                targets.add(extra)
            mass /= sum((v ^ x).bit_count() == 1 for x in targets)
        return mass

    p = keep()
    # Directions outside this word are never missing at its last vertex.
    return p, sum((p - keep(walk[-1] ^ (1 << i)) for i in set(word)), F(0))


def ordered_counts(word, ranks):
    """Direct deletion simulation, same coordinate order at every node."""
    v = 0
    gone = set()
    for direction in word:
        w = v ^ (1 << direction)
        if w in gone:
            return 0, 0
        gone.add(v)
        gone.update(v ^ (1 << k) for k in range(len(ranks))
                    if ranks[k] < ranks[direction])
        v = w
    return 1, sum((v ^ (1 << k)) in gone for k in range(len(ranks)))


def global_order_counts(word):
    """Average over relative ranks in the word, equivalently random labels."""
    r = max(word, default=-1) + 1
    alive = missing = 0
    for ranks in permutations(range(r)):
        p, m = ordered_counts(word, ranks)
        alive += p
        missing += m
    return F(alive, factorial(r)), F(missing, factorial(r))


def literal_random(word):
    """Small independent cross-check by enumerating all local permutations."""
    r = max(word, default=-1) + 1
    multiplicities = {(0, frozenset()): 1}
    for direction in word:
        updated = {}
        for (v, gone), count in multiplicities.items():
            w = v ^ (1 << direction)
            if w in gone:
                continue
            for order in permutations(range(r)):
                new = set(gone)
                new.add(v)
                for k in order:
                    if k == direction:
                        break
                    new.add(v ^ (1 << k))
                key = w, frozenset(new)
                updated[key] = updated.get(key, 0) + count
        multiplicities = updated
    denom = factorial(r) ** len(word)
    mass = F(sum(multiplicities.values()), denom)
    total = sum(count * sum((v ^ (1 << k)) in gone for k in range(r))
                for (v, gone), count in multiplicities.items())
    return mass, F(total, denom)


def repeated_word(j, i, k):
    word = list(range(j - 1))
    word.insert(k, word[i])
    return tuple(word)


def audit_words():
    for j in range(1, 6):
        for word in product(range(3), repeat=j):
            assert literal_random(word) == random_order_counts(word), word
    print("Direct random deletion vs survival formula: all 363 words on 3 labels, lengths 1..5.")
    for independent, limit in [(True, 12), (False, 7)]:
        calculate = random_order_counts if independent else global_order_counts
        label = "independent" if independent else "common"
        print("\nOrder:", label)
        for j in range(2, limit + 1):
            delta = F(0)
            loss = F(0)
            nonzero = []
            for i, k in combinations(range(j), 2):
                word = repeated_word(j, i, k)
                alive, mass = calculate(word)
                loss += 1 - alive
                bias = mass - F(3, 2) * alive
                delta += bias
                if bias:
                    nonzero.append((i + 1, k + 1, str(alive), str(mass / alive), str(bias)))
            expected = (F(0) if j == 2 else F(1, 4) if j == 3
                        else F(17, 12) if independent else F(4, 3))
            assert delta == expected, (label, j, nonzero)
            assert loss == (3 * j - 4) * F(1, 2)
            print("j =", j, "loss =", loss, "delta =", delta,
                  "  (i,k,alive,mean,bias) =" if j in (3, 4) else "",
                  nonzero if j in (3, 4) else "")


class Interval:
    """Closed rational intervals with exact endpoint arithmetic."""
    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = self.lo if hi is None else F(hi)
        assert self.lo <= self.hi

    def __add__(self, other):
        other = as_interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-as_interval(other))

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        other = as_interval(other)
        v = [x * y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(min(v), max(v))

    __rmul__ = __mul__

    def reciprocal(self):
        assert self.lo > 0 or self.hi < 0
        return Interval(1 / self.hi, 1 / self.lo)

    def __truediv__(self, other):
        return self * as_interval(other).reciprocal()

    def __rtruediv__(self, other):
        return self.reciprocal() * other

    def __pow__(self, k):
        assert isinstance(k, int) and k >= 0
        v = Interval(1)
        for _ in range(k):
            v *= self
        return v

    def inside(self, lo, hi):
        assert F(lo) < self.lo <= self.hi < F(hi), (lo, hi, self.show())

    def show(self, places=12):
        scale = 10**places
        def digits(k):
            return ("-" if k < 0 else "") + str(abs(k) // scale) + "." + str(abs(k) % scale).zfill(places)
        return "[" + digits(self.lo * scale // 1) + ", " + digits(-(-self.hi * scale // 1)) + "]"


def as_interval(x):
    return x if isinstance(x, Interval) else Interval(x)


def input_boxes():
    z = F(2, 3)
    zsum = 2 * sum(z**(2*j + 1) / (2*j + 1) for j in range(91))
    rem = 2 * z**183 / (183 * (1 - z*z))
    assert F("1.60943791243410037460") < zsum < zsum + rem < F("1.60943791243410037461")
    b = Interval("1.60943791243410037460", "1.60943791243410037461")
    c = Interval("2.84053224172356047116", "2.84053224172356047117")
    def t(x, n):
        return sum((-x/5)**i / factorial(i) for i in range(n + 1))
    assert c.lo * t(c.lo, 30) < zsum
    assert c.hi * t(c.hi, 31) > zsum + rem
    return c, b


def second_order(independent):
    c, b = input_boxes()
    a = c / 5
    q = a*b
    w = 1-q
    a.inside("0.568", "0.569")
    w.inside("0.085", "0.086")
    k3 = F(3, 2)
    A = (b*(k3+b/2)-q*(k3+a/2))/w
    C = a*(k3+a/2-A)
    A1 = C-a/2
    A0 = A-k3*b+q/2
    H = A0+c-a
    ap = a*(1-b)/(c*w)
    bp = b*(1-a)/(c*w)
    qp = b*ap+a*bp
    bpp = bp*(-ap-ap/(1-a)+qp/w)
    Ap = (bp*(k3+b)-qp*(k3+a/2)-q*ap/2+A*qp)/w
    Hp = Ap-k3*bp+qp/2+1-ap
    h = H/bp
    means = (A0, A1, A, C, A, C, A)
    deltas = (0, 0, 0, F(1, 4), F(17, 12) if independent else F(4, 3))
    G = []
    for j in range(6):
        t = b if j % 2 == 0 else a
        k = 0 if j == 0 else 1 if j == 1 else k3
        variance = Interval(0)
        if j >= 1:
            variance += q*q/12
        if j >= 2:
            variance += t*t/4
            if not independent:
                variance += t*q/6
        second = means[j]**2+variance
        G.append(t*deltas[min(4,j)] + t*(k+t)*means[j+1]
                 + second/2 - t*t*k/2 - t**3/3)
    Z = G[0]-b*G[1]+q*(G[2]-b*G[3])+q*q*(G[4]-b*G[5])/w
    J = Z+(c-2*a)*A0-a*(c-a)
    D = J+h*Hp-h*h*(bp*bp+bpp)/2
    rate = a*w*D*D/4
    rstar = D/bp
    H.inside("24.57287504164", "24.57287504165")
    h.inside("8.60246849354", "8.60246849355")
    Z.inside("592.11452058", "592.11452060")
    J.inside("628.83062789", "628.83062791")
    D.inside("84.28184698", "84.28184700")
    rate.inside("86.42833745", "86.42833747")
    values = dict(a=a, b=b, q=q, A=A, C=C, A0=A0, H=H, hstar=h, ap=ap, bp=bp,
                  qp=qp, bpp=bpp, Hp=Hp, Z=Z, J=J, D=D, rate=rate, rstar=rstar)
    for j, g in enumerate(G):
        values["G" + str(j)] = g
    print("\nIndependent orders" if independent else "\nCommon order")
    for name, value in values.items():
        print(name.ljust(8), value.show())
    return values


if __name__ == "__main__":
    audit_words()
    i = second_order(True)
    c = second_order(False)
    for name in ("Z", "J", "D", "rate", "rstar"):
        assert max(i[name].lo, c[name].lo) <= min(i[name].hi, c[name].hi)
    print("\nAll checks passed.")
