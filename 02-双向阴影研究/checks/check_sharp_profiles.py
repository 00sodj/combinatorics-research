"""Finite arithmetic checks for sharp-profiles.tex. Python 3.10+, standard library.

All calculations use integers and fractions. The factors u^(+/-1/2)
in Section 6 are cancelled algebraically before the two comparisons.
These checks complement the proof and do not test the asymptotic estimates.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import comb


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


@lru_cache(None)
def ratio(z, k):
    """Return R_z(k) in the notation of the paper."""
    if k == 0:
        return F(1)
    return ratio(z, k - 1) * F(z - k + 1, z + k)


@lru_cache(None)
def central(j):
    return F(comb(2 * j, j), 4**j)


@lru_cache(None)
def profile(m, j, k, ell):
    """Count prefixes directly, without the difference identity."""
    layer = m - k + ell
    t = 2 * j - 1
    count = sum(
        comb(t, b) * choose(2 * m - t, layer - b)
        for b in range(max(j - k, 0), t + 1)
    )
    return F(count, comb(2 * m, layer))


def increment(m, j, k, ell):
    return profile(m, j + 1, k, ell) - profile(m, j, k, ell)


def check_profiles(m):
    compared = 0
    for k in range(m + 1):
        for ell in range(m + 1):
            values = [profile(m, j, k, ell) for j in range(1, m + 1)]
            assert min(values) >= F(1, 2) and max(values) <= 1
            variation = sum(abs(y - x) for x, y in zip(values, values[1:]))
            assert variation <= (1 if k * ell else F(1, 2))
            for j in range(1, m):
                right = m - j
                predicted = (
                    F(j * ell - k * right, 2 * j * right)
                    * F(
                        choose(2 * j, j - k) * choose(2 * right, right + ell),
                        comb(2 * m, m - k + ell),
                    )
                )
                assert increment(m, j, k, ell) == predicted
                compared += 1
    for i in range(1, m + 1):
        for j in range(1, m + 1):
            deficit = 1 - profile(m, j, i - 1, m - i)
            expected = F(1, comb(2 * m, 2 * i - 1)) if j == i else 0
            assert deficit == expected
    return compared


def check_transform(m):
    compared = 0
    parameters = (F(1, 3), F(2), F(7, 3), F(m + 6, 2), F(2 * m), F(9999, 100))
    for j in range(1, m):
        for a in parameters:
            for z in (a, -m - a):
                finite_sum = sum(
                    k * ratio(j, k) * ratio(z, k) for k in range(1, j + 1)
                )
                assert finite_sum == F(j * z, 2 * (j + z))
            left = sum(
                4 * central(m) * ratio(m, k) * ratio(a, k) * increment(m, j, k, 0)
                for k in range(1, m + 1)
            )
            right = sum(
                4 * central(m) * ratio(m, k) * ratio(-m - a, k) * increment(m, j, 0, k)
                for k in range(1, m + 1)
            )
            common = central(j) * central(m - j) / (j + a)
            assert left == -common * a
            assert right == common * (m + a)
            assert left + a * right / (m + a) == 0
            compared += 1
    return compared


def main():
    if not __debug__:
        raise RuntimeError("Run without the Python -O option so that assertions are enabled.")
    cases = pairs = 0
    for m in range(1, 21):
        cases += check_profiles(m)
        pairs += check_transform(m)
        profile.cache_clear()
    print("All exact checks passed for m = 1 through 20.")
    print(f"Equation (3) checked in {cases:,} cells.")
    print("Range, total variation and point-isolating tests passed.")
    print(f"Equation (9) checked in {2 * pairs:,} cases.")
    print(f"Opposite increments in Section 6 checked in {pairs:,} cases.")


if __name__ == "__main__":
    main()
