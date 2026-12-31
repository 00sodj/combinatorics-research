"""Finite integer proof of inequality (2) in biased.tex for n <= 5.

Python 3.10+, standard library. Keep check_biased.py and
check_conditioning.py next to this file. No LP oracle or input data.
"""
from collections import Counter
from itertools import product
from check_biased import all_u, chi, dot, drops
from check_conditioning import cut_or_flow

if not __debug__:
    raise SystemExit("Enable Python assertions by removing -O.")


def certify(n):
    N = 1 << n
    X = range(N)
    sigma = [[chi(x,1 << i) for i in range(n)] for x in X]
    shifts = sorted(product((0,2,4),repeat=max(n-2,0)), key=sum)
    counts = Counter()
    for a in all_u(n):
        # b_i = N [D_{i,...,n}(a) - D_{i+1,...,n}(a)], one-based in the text.
        b = drops(a,range(n))
        assert min(b) >= 0
        mass = sum(a)
        for step in shifts:
            # Move step[i] from i to i+1. The last transfer is fixed at zero.
            t = (0,) + step + (0,0)
            w = [b[i] + t[i] - t[i+1] for i in range(n)]
            if min(w) < 0:
                continue
            assert sum(w) == sum(b)
            net = [mass - N*a[x] + dot(w,sigma[x]) for x in X]
            # Positive supply can move only to supersets.
            if cut_or_flow(net) is None:
                counts[step] += 1
                break
        else:
            raise AssertionError((n,a,b))
    total = sum(counts.values())
    direct = counts[(0,)*max(n-2,0)]
    assert total == (0,3,6,20,168,7581)[n]
    print(f"n={n}  total={total}  no transfer={direct}  adjusted={total-direct}")
    return total-direct


if __name__ == "__main__":
    assert [certify(n) for n in range(1,6)] == [0,0,0,6,865]
