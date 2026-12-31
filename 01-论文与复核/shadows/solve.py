"""Exact optimization for uniform t-intersecting families with priced shadows.

The one-depth example:   python solve.py 22 10 2 --table
One depth, t > 1:        python solve.py 17 8 2 --t 3 --a 2
Multiple depths:         python solve.py 22 10 --t 4 --price 1=2/5 --price 5=1/2
The size problem alone:  python solve.py 22 10 --t 4 --table

No external packages or floating point decisions. See shadow-t.pdf.
"""
from __future__ import annotations

import argparse
import sys
from dataclasses import dataclass
from fractions import Fraction
from math import comb
from typing import Iterator, Iterable, Mapping

@dataclass(frozen=True)
class Candidate:
    index: int  # -1 for the unrestricted full layer, 0 for empty
    block: int
    threshold: int
    size: int
    counts: tuple[int, ...]

    @property
    def name(self) -> str:
        return 'full' if self.index < 0 else ('empty' if self.index == 0 else f'H{self.index}')


def profiles(n: int, R: int, t: int, depths: Iterable[int]) -> Iterator[Candidate]:
    """Yield candidates in descending order, retaining the requested depths.

    Counts are in precisely the supplied order, including any repetitions.
    There are O((R-t+1)(1+len(depths))) integer arithmetic operations after
    initial binomial coefficients. Bit complexity depends on n and R.
    """
    depths = tuple(depths)
    if not (1 <= t <= R <= n):
        raise ValueError('require 1 <= t <= R <= n')
    if not all(1 <= k <= R for k in depths):
        raise ValueError('all shadow depths must be between 1 and R')
    d, m, T = t-1, R-t+1, n-2*R+t-1
    if T < 0:
        yield Candidate(-1, 0, 0, comb(n, R), tuple(comb(n, R-k) for k in depths))
    else:
        # H_m consists of the R-subsets of the first d+2m-1 positions.
        levels = (0, *depths)
        v = [comb(d+2*m-1, R-k) for k in levels]
        C = v.copy()
        yield Candidate(m, d+2*m-1, R, C[0], tuple(C[1:]))
        A = T+1
        for w in range(1, m):
            j = m-w
            # A = binom(T+2w-1,w), B = binom(T+2w-1,w-1).
            if w > 1:
                A = A * (T+2*w-2) * (T+2*w-1) // (w*(T+w-1))
            B = A*w//(T+w)
            # From binom(N,p) compute binom(N-2,p-1), binom(N-2,p-2).
            N = d+2*j+1
            denom = N*(N-1)
            for row, k in enumerate(levels):
                p = d+j+1-k
                old = v[row]
                v[row] = old*p*(N-p)//denom
                next_depth = old*p*(p-1)//denom
                C[row] += A*v[row]-B*next_depth
            yield Candidate(j, d+2*j-1, d+j, C[0], tuple(C[1:]))
    yield Candidate(0, 0, 0, 0, (0,)*len(depths))


def solve(n: int, R: int, t: int, a: Fraction, prices: Mapping[int, Fraction],
          *, ratio: bool = False, table: bool = False) -> tuple[Fraction, list[Candidate]]:
    """Maximize the score, or minimize priced-shadow/size on nonempty families."""
    a = Fraction(a)
    levels = sorted(prices)
    b = [Fraction(prices[k]) for k in levels]
    if any(z < 0 for z in b):
        raise ValueError('shadow prices must be nonnegative')
    if ratio and not any(b):
        raise ValueError('ratio mode requires a positive price')
    if table:
        print('candidate\tblock\tthreshold\tsize', *('shadow-'+str(k) for k in levels),
              'ratio' if ratio else 'score', sep='\t')
    best = None
    opt = []
    for z in profiles(n, R, t, levels):
        if ratio and z.size == 0:
            continue
        cost = sum((price*card for price, card in zip(b,z.counts)), Fraction(0))
        value = cost/z.size if ratio else a*z.size-cost
        if table:
            print(z.name, z.block, z.threshold, z.size, *z.counts, value, sep='\t')
        if best is None or (value < best if ratio else value > best):
            best, opt = value, [z]
        elif value == best:
            opt.append(z)
    return best, opt[::-1]


def describe(n, R, t, a, prices, ratio, value, opt):
    if not ratio and a == 0 and not any(prices.values()):
        return 'Every t-intersecting family is optimal.'
    lines = []
    if any(not z.size for z in opt):
        lines.append('The empty family is optimal.')
    nonempty = [z for z in opt if z.size]
    if not nonempty:
        return 'Only the empty family is optimal.'
    if n == 2*R and t == 1 and not any(b for k,b in prices.items() if k < R):
        lines.append('All nonempty optima: choose one set from each complementary pair.')
        count = f'2^{comb(n,R)//2}' + (' + 1' if len(nonempty) < len(opt) else '')
    elif nonempty[0].index < 0:
        lines.append('The only nonempty optimum is the full layer.')
        count = str(len(opt))
    else:
        for z in nonempty:
            lines.append(f'{z.name}: take any {z.block} points and require at least '
                         f'{z.threshold} of them. Family size = {z.size}.')
        count = str(sum(comb(n,z.block) for z in nonempty) + len(opt)-len(nonempty))
    lines.append('Number of labelled optimal families = '+count)
    return '\n'.join(lines)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('n', type=int, help='ground set size')
    ap.add_argument('R', type=int, help='set size (r+1 in the Li-Wu problem)')
    ap.add_argument('k', type=int, nargs='?', help='single depth at price 1. Omit for size alone or use --price')
    ap.add_argument('--t', type=int, default=1, help='required intersection size, default 1')
    ap.add_argument('--a', default='1', help='reward per member, default 1')
    ap.add_argument('--price', action='append', default=[], metavar='k=b', help='price b at depth k. May be repeated')
    ap.add_argument('--ratio', action='store_true', help='minimize weighted shadow cost per member')
    ap.add_argument('--table', action='store_true', help='write tab-separated candidate data to the terminal')
    ap.add_argument('--sperner', action='store_true', help='also use Li-Wu Corollary 1.9(ii) for a single depth')
    p = ap.parse_args()
    if p.k is not None and p.price:
        ap.error('use either positional k or --price, not both')
    try:
        a = Fraction(p.a)
        prices = {} if p.k is None else {p.k: Fraction(1)}
        for field in p.price:
            lev, val = field.split('=', 1)
            k, b = int(lev), Fraction(val)
            if b < 0:
                raise ValueError('shadow prices must be nonnegative')
            prices[k] = prices.get(k, Fraction())+b
        if p.sperner and (p.t != 1 or a != 1 or p.ratio or p.k is None or
                          not (2 <= p.k < p.R and p.n >= 2*p.R)):
            raise ValueError('--sperner requires t=1, a=1, 2 <= k <= R-1, n >= 2R and positional k')
        if hasattr(sys, 'set_int_max_str_digits'):
            # This process prints exact binomial counts, which can have many digits.
            sys.set_int_max_str_digits(0)
        value, opt = solve(p.n,p.R,p.t,a,prices,ratio=p.ratio,table=p.table)
        print('Minimum ratio =' if p.ratio else 'Maximum score =', value)
        print(describe(p.n,p.R,p.t,a,prices,p.ratio,value,opt))
        if p.sperner:
            q = p.n-p.R
            size = value+sum(comb(p.n,q+i) for i in range(1,p.k+1))
            print(f'Li-Wu corollary: maximum size of a {p.n-2*p.R+1}-intersecting, '
                  f'{p.k}-Sperner family = {size}.')
    except (ValueError,ZeroDivisionError) as exc:
        ap.error(str(exc))


if __name__ == '__main__':
    main()
