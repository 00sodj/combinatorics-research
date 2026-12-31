"""Alternate middle-range audit for n=125,...,299, with no main-script inputs.

Enumerate counts of the different degrees, compute transmission moments
without building full trees, and bound every finalist by direct path sums.
"""

from functools import lru_cache
from audit_unique import ratios


def check(test, *details):
    if not test:
        raise ArithmeticError(details)


def multiplicities(left, cap):
    if not left:
        yield ()
        return
    if cap == 0:
        return
    for count in range(left//cap+1):
        group = (cap+1,)*count
        for tail in multiplicities(left-count*cap, cap-1):
            yield group+tail


@lru_cache(None)
def cores(m):
    result = []
    for root_degree in range(3, m):
        for sub in multiplicities(m-root_degree, root_degree-2):
            children = (root_degree,)+sub
            k = len(children)
            parents = tuple(i for i, c in enumerate(children) for _ in range(c))
            check(len(parents) == k-1+m)
            p = (-1,)+parents[:k-1]
            path = parents[k-1:]
            ranges = []
            start = 0
            for i in range(k):
                end = start
                while end < m and path[end] == i:
                    end += 1
                ranges.append((start, end))
                start = end
            result.append((p, tuple(ranges)))
    counts = [1]+[0]*(m-2)
    for a in range(1, m-1):
        for b in range(a, m-1):
            counts[b] += counts[b-a]
    check(len(result) == counts[-1]-1)
    return result


@lru_cache(None)
def unit_moments(n, length):
    values = [j*(n-2*length+j-1) for j in range(1, length+1)]
    return length, sum(values), sum(v*v for v in values)


def variance(n, m, parent, paths):
    k = len(parent)
    h, r = divmod(n-k, m)
    sizes = [1]*k
    for i in reversed(range(k)):
        first, last = paths[i]
        sizes[i] += h*(last-first)+max(0, min(last, r)-first)
        if i:
            sizes[parent[i]] += sizes[i]
    check(sizes[0] == n)
    root_row = sum(sizes[1:])+m*h*(h+1)//2+r*(h+1)
    level = [0]*k
    rows = squares = 0
    for i, (first, last) in enumerate(paths):
        if i:
            level[i] = level[parent[i]]+n-2*sizes[i]
        y = level[i]
        rows += y
        squares += y*y
        if first == last:
            continue
        big = max(0, min(last, r)-first)
        for number, length in ((big, h+1), (last-first-big, h)):
            if number:
                a, b, c = unit_moments(n, length)
                rows += number*(a*y+b)
                squares += number*(a*y*y+2*b*y+c)
    return n*squares-rows**2, (n*root_row+rows)**2


def direct(n, m, core_parent, paths, cutoff):
    k = len(core_parent)
    h, r = divmod(n-k, m)
    vertices = [()]
    for i in range(1, k):
        vertices.append(vertices[core_parent[i]]+(i,))
    for i, (first, last) in enumerate(paths):
        for j in range(first, last):
            cur = vertices[i]
            for _ in range(h+(j < r)):
                cur = cur+(len(vertices),)
                vertices.append(cur)
    check(len(vertices) == n)
    x = [1]*n
    for power in range(21):
        total = sum(x)
        root = sum(len(path)*v for path, v in zip(vertices, x))
        mass = [0]*n
        for path, v in zip(vertices, x):
            for u in path:
                mass[u] += v
        y = [root+len(path)*total-2*sum(mass[u] for u in path)
             for path in vertices]
        if power == 0:
            U = sum(y)
        x, prev = y, x
    check(all(n*cutoff.denominator*v < U*cutoff.numerator*u
              for u, v in zip(prev, x)), n, m, core_parent)


def run():
    total = refined = 0
    for n in range(125, 300):
        H = sum(n >= threshold for threshold in (150, 175, 200, 230, 255))+5
        M = [m for m in range(2, n) if H*m < n-1]
        bounds = {m: ratios(n, m, 18) for m in M}
        best = max(M, key=lambda m: bounds[m][0])
        limit = bounds[best][0]
        check(all(limit > bounds[m][1] for m in M if m != best), n, best)
        ratio = limit*(limit-1)
        for m in M:
            for parent, paths in cores(m):
                top, bottom = variance(n, m, parent, paths)
                total += 1
                if top*ratio.denominator >= bottom*ratio.numerator:
                    direct(n, m, parent, paths, limit)
                    refined += 1
        if n % 25 == 24:
            print(n, total, refined, flush=True)
    print("Alternate middle-range verification passed.")


if __name__ == "__main__":
    run()
