"""Integer certificate for the 128-point example in mixed-one-block.pdf.

Python 3.10 or later. No floating point, external solver, files or packages.
The path sign test is run from both ends to the same odd observation.
A separate full-length transfer checks the decisive cells.
"""
from collections import defaultdict
from math import comb

M, B, J, K = 64, 4, 32, 11
# Each extreme block mask records + (1), - (2), or both (3).
A = 10324522138809423482046779486228818152
N = 11975573020964041433067793888190275875
P = 3064859162452660835542481582183574156
H = 3555209866639931134539830993450603682
DIFF = 2398277315133674559679959433639392388072754701918476454436178639349164


def C(n, r):
    return comb(n, r) if 0 <= r <= n else 0


def check(claim, *msg):
    if not claim:
        raise ArithmeticError(msg)


def majority(k, l, j):
    size = M-k+l
    return sum(C(2*j-1, h) * C(2*(M-j)+1, size-h)
               for h in range(max(0, j-k), min(2*j-1, size)+1))


def half(start, steps):
    """Endpoint height -> (all paths, nonempty edge, mixed edge)."""
    level = {(2*start, 0): 1}
    for s in range(1, steps+1):
        nxt = defaultdict(int)
        for (h, mask), value in level.items():
            for v in (h+1, h-1):
                flag = (1 if v > 0 else 2) if s % 2 and s < 2*B else 0
                nxt[v, mask | flag] += value
        level = nxt
    out = defaultdict(lambda: [0, 0, 0])
    for (h, mask), value in level.items():
        check(mask in (1, 2, 3), h, mask)
        out[h][0] += value
        if mask & 1:
            out[h][1] += value
        if mask == 3:
            out[h][2] += value
    return dict(out)


def count(left, right, k, l):
    """Join the independent prefix and reversed suffix at time 2J-1."""
    total = accepted = 0
    for h, (n, a, mixed) in left.items():
        if h not in right:
            continue
        v, u, two = right[h]
        total += n*v
        accepted += a*u - (mixed*two if h < 0 else 0)
    check(total == C(2*M, M-k+l), k, l, total)
    return accepted


def direct(k, l):
    """Independent transfer over all 128 steps with an explicit sign mask."""
    level = {(2*k, 0): 1}
    for s in range(1, 2*M+1):
        i = (s+1)//2 if s % 2 else 0
        nxt = defaultdict(int)
        for (h, mask), value in level.items():
            for v in [h+1, h-1]:
                if abs(v-2*l) > 2*M-s:
                    continue
                bit = 0
                if v > 0:
                    if 1 <= i <= B:
                        bit = 1 << (i-1)
                    if M-B < i <= M:
                        bit = 1 << (i-M+2*B-1)
                    if i == J:
                        bit = 1 << (2*B)
                nxt[v, mask | bit] += value
        level = nxt
    block = (1 << B)-1
    def rule(mask):
        L = mask & block
        R = (mask >> B) & block
        centre = mask >> (2*B)
        return bool(L and R and (L == block or R == block or centre))
    check(sum(level.values()) == C(2*M, M-k+l), k, l)
    return sum(value for (_, mask), value in level.items() if rule(mask))


def main():
    left = [half(k, 2*J-1) for k in range(M+1)]
    right = [half(l, 2*(M-J)+1) for l in range(M+1)]
    cells = {(k,l): count(left[k], right[l], k, l)
             for k in range(M+1) for l in range(M+1)}
    check(cells[0,0] == A and C(2*M, M) == 2*N, "size")
    check(cells[K,0] == cells[0,K] == P, "one-sided counts")
    check(majority(K,0,J) == majority(0,K,M+1-J) == H, "threshold")
    check(A*H - N*P == DIFF > 0, "cross product")
    print("A =", A)
    print("N =", N)
    print("P =", P)
    print("H =", H)
    print("A*H-N*P =", DIFF)
    for j in range(1, M+1):
        check(majority(0,0,j) == N, j)
        k, l = (K,0) if j <= J else (0,K)
        check(A*majority(k,l,j) > N*cells[k,l], j, k, l)
    print("Every one of the 64 single nonempty indices is excluded.")

    check(0 < A < N, "mixture probabilities")
    for (k,l), f in cells.items():
        gap = 2*N*f - A*(majority(k,l,1)+majority(k,l,M))
        check(gap > 0 if k or l else gap == 0, k, l, gap)
    print("Endpoint mixture verified at", len(cells), "pairs, strict off (0,0).")
    for k,l in [(0,0),(K,0),(0,K),(1,0),(0,1),(1,1),(5,0),(0,5),(20,0),(0,20)]:
        check(cells[k,l] == direct(k,l), "independent transfer", k, l)
    print("Independent full-length transfer agrees at all ten selected cells.")


if __name__ == "__main__":
    main()
