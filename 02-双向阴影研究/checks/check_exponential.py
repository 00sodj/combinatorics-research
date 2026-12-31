"""Check the weights of exponential-deficit.tex on structured sign rules.

This is a finite, exact check of the construction, not a proof of its
uniform constants. The large common tails are counted by reflection.
For h=0 the gain away from A_p is ignored. For h>0 we use a direct
reflection lower bound; the rule accepts whenever A_p occurs then.
Uses check_continuation.py for short free walks and short bridges.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from check_continuation import bits, bridge, free, signs, cen, ret

if not __debug__:
    raise SystemExit("Enable assertions.")


def powers(n):
    return [1 << i for i in range(n.bit_length())]


@lru_cache(None)
def return_count(t, r):
    """Free walks ending at their first zero at or after t."""
    if t < 0 or t > r:
        return 0
    if not t:
        return int(r == 0)
    k, z = divmod(t * cen(t) * cen(r - t), r)
    assert not z
    return k


@lru_cache(None)
def ends(n, a):
    """From height 2a to zero. Return all, all-minus and all-plus counts."""
    assert n >= 1
    b = n - abs(a)
    t = comb(2*n, b) if b >= 0 else 0
    one = t - (comb(2*n, b-1) if b >= 1 else 0)
    return t, int(a <= 0)*one, int(a >= 0)*one


def quotient(x, y):
    if not y:
        assert x <= 0
        return Q(0)
    return Q(x, y)


def check(m, p, q, mask):
    # Family (x_p and some + from q on) or (mask contained and
    # every sign after p positive).  The mask is nonempty and before p.
    assert 2 <= p < q <= m and 0 < mask <= bits(p-1)
    b, n, N = q-1, m-q+1, cen(m)
    pivot = 1 << (p-1)
    middle = bits(b) ^ bits(p)
    extra = lambda s: s & (middle | mask) == (middle | mask)
    # A forced positive suffix guarantees both tail tests.
    def Y(s, v):
        x = s | (bits(b) ^ bits(v))
        return bool(x & pivot) or extra(x)

    def count_positive(s, h):
        all_, minus, plus = ends(n, h)
        return all_ - minus if s & pivot else plus*extra(s)

    H, X, Z = {}, {}, {0:0}
    joint, twosided = {}, {}
    for hgt, s, z in free(b):
        multiplicity = free(b)[hgt, s, z]
        mass = multiplicity * count_positive(s, hgt)
        for i in range(q):
            if i >= p or not (z & (bits(p) ^ bits(i))):
                Z[i] = Z.get(i, 0) + mass
    gamma = Q(Z[p], N)
    assert 0 < gamma <= Q(1,2)
    # s_* = p on these examples
    for r in range(1, p):
        good = sum(k*count_positive(bits(r) | s << r, h)
                   for (h, s, z), k in free(b-r).items())
        H[r] = Q(good, cen(m-r))
    assert H[p-1] < Q(19,25)

    for r in range(p, q):
        # Failure of [r] followed by an ordinary bridge
        X[r] = sum(k*ends(n, h)[1] for (h, s, z), k in free(b-r).items())
        for t in range(1, r+1):
            pref = [(s, k) for (s, z), k in bridge(r).items() if ret(z,t) == r]
            denom = sum(k for s, k in pref)
            assert denom == return_count(t,r)
            count = 0
            for s, k in pref:
                for y, num in signs(b-r).items():
                    if Y(s | y << r,b) and Y((bits(r)^s) | y << r,b):
                        count += k*num
            joint[t,r] = Q(count, 4**(b-r)) * cen(m-r)
        for i in range(p):
            overlap = 0
            for (s, z), k in bridge(r).items():
                u = ret(z, i)
                if u < p and Y(s | bits(u), r) and Y((bits(r)^s) | bits(u), r):
                    overlap += k
            twosided[i,r] = overlap

    dyad, small = powers(q-p), powers(min(p,q-p))
    end = {d:min(q-1, p+2*d-2) for d in dyad}
    T, M = {}, {}
    for d in reversed(dyad):
        candidates = []
        for t in range(1, end[d]+1):
            if d >= 2*max(p,t):
                continue
            limit = q-1 if d >= max(p,t) else end[d]
            num = sum(joint[t,r] for r in range(max(t,p+d-1), limit+1))
            den = sum(return_count(t,r)*cen(m-r) for r in range(p,end[d]+1))
            candidates.append(Q(num,den))
        T[d] = max(*candidates,T.get(2*d,Q(0)))
    for c in small:
        M[c] = max(Q(sum(k*Y(s,p+c-1) for (s,z),k in bridge(u).items()),cen(u))
                   for u in range(p-c+1))
    td = {d:T[d]-T.get(2*d,0) for d in dyad}
    md = {c:M[c]-M.get(2*c,0) for c in small}
    assert min(*td.values(), *md.values()) >= 0
    assert sum(td.values()) == T[1] and sum(md.values()) == M[1] <= 1

    # All probabilities below are expressed as counts with denominator N.
    # Compute P(A_j) by counting the events R_i < j <= V, including
    # a possible crossing of the two cuts. P and U have the meanings of §4.
    beta, K, B = Q(0), Q(0), Q(0)
    ledger = []
    for i in range(q):
        left = [return_count(i,r) for r in range(q)]
        for h in range(m+1):
            right = [return_count(h,m-v) for v in range(q)]
            active = {}
            for j in range(p, q+1):
                if m-h < j or j <= i:
                    active[j] = N
                else:
                    active[j] = N - sum(left[r]*(cen(m-r) -
                        sum(cen(v-r)*right[v] for v in range(r,j)))
                        for r in range(i,j))
            P = {j:sum(left[r]*cen(v-r)*right[v]
                       for v in range(p,j) for r in range(i,p))
                 for j in range(p+1,q+1)}
            U = {j:P[j] + active[p] - active[j] for j in P}
            assert min(U.values()) >= 0
            due = sum(td[d]*U[end[d]+1] for d in dyad)
            refund = sum(md[c]*U[p+c] for c in small)
            new = sum(td[d]*P[end[d]+1] for d in dyad)
            more = sum(md[c]*P[p+c] for c in small)
            if h == 0:
                # Only a left cut. Exact gain on A_p, omit all other gains.
                loss = sum(left[r]*X[r] for r in range(p,q))
                gain = active[p]-loss-Z[i]
                assert active[p] == N - sum(left[r]*cen(m-r) for r in range(p))
                beta = max(beta, quotient(gamma*active[p]-gain, due))
            else:
                both = sum(twosided[i,v]*right[v] for v in range(p,q)) if i < p else 0
                assert 0 <= both <= N-active[p]
                K = max(K, quotient(new, both+refund))
                B = max(B, quotient(more, both))
                gain = Q(active[p]+both,2)
            ledger.append((i,h,active,gain))
    # Use the exact required ratios for this individual instance. These are
    # measured uniformly over all cuts before a single weight is assigned.
    weights = {j:Q(0) for j in range(p,q+1)}
    for d in dyad:
        weights[end[d]+1] += beta*td[d]
    for c in small:
        weights[p+c] += beta*K*md[c]
    weights[p] = gamma - sum(weights.values())
    if m <= 8:
        def accepts(s):
            return bool((s & pivot and s >> b) or
                        (extra(s) and s >> b == bits(m-b)))
        paths = bridge(m)
        assert gamma*N == sum(k*accepts(s) for (s,z),k in paths.items())
        for i,h,active,gain in ledger:
            counts = {j:0 for j in active}
            inc = 0
            for (s,z),k in paths.items():
                r = ret(z,i)
                v = (z & bits(m-h+1)).bit_length() - 1
                forced = bits(r) | (bits(m)^bits(v))
                for j in counts:
                    counts[j] += k*bool(forced & (1<<(j-1)))
                if h or forced & pivot:
                    inc += k*(accepts(s|forced)-accepts(s))
            assert counts == active and inc >= gain
            if h == 0:
                assert inc == gain
        return len(ledger)
    assert min(weights.values()) >= 0 and sum(weights.values()) == gamma
    assert beta*K*(1+B) <= Q(1,4)
    for i,h,active,gain in ledger:
        assert sum(w*active[j] for j,w in weights.items()) <= gain, (i,h)
    # i >= q makes every compared position active and the rule accepts.
    assert 1-gamma >= gamma
    return len(ledger)+(m-q+1)*(m+1), beta, K, B, weights


def main():
    tests = [(8,2,3,1),(8,2,4,1),(8,2,5,1),(7,3,5,1),(8,3,6,3)]
    print("Separate small-rank checks of the counting formulas only:",
          sum(check(*params) for params in tests), "nontrivial cuts")
    cases = [(80,2,4,1),(120,2,5,1),(160,3,6,3),(200,3,7,2),
             (240,4,8,1),(280,2,9,1),(320,4,10,7)]
    count = 0
    for m,p,q,mask in cases:
        # Complementary word pairs missing. One orientation with x_p
        # present has an all-minus tail. Its opposite rescues exactly
        # the words with no positives on the mask or the middle.
        missing = (1<<(q-2)) - (1<<(p-1-mask.bit_count()))
        ell = missing.bit_length()
        assert q <= 3*ell and m >= 40*ell
        cuts,beta,k,b,w = check(m,p,q,mask)
        assert cuts == (m+1)**2
        count += cuts
        # Rounding is for printing only.
        print("m p q mask", m,p,q,mask, "cuts",cuts, "support",
              [s for s,v in w.items() if v], "beta K B",
              *(format(float(x),".6g") for x in (beta,k,b)))
    print("PASS:", count, "pairs of cuts checked on",len(cases),
          "rules using the same weights across all cuts within each rule.")
    print("The large-rank assertion and its constants require the written proof.")


if __name__=="__main__":
    main()
