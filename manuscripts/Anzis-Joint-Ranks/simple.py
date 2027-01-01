"""Uniform binary certificate for the two residue lists, using four flag bits.

Run with Python 3.10+ and assertions enabled. The optional --wide switch adds
the larger window check. No external packages or archived counts are used.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import prod
import sys


# Two-bit column vectors, with e1=2 and e2=1. A matrix with columns
# x,y is encoded as 4*x+y. Addition is xor, I is 9.
def act(M, x):
    return ((M >> 2) if x & 2 else 0) ^ ((M & 3) if x & 1 else 0)


def mul(M, N):
    return 4 * act(M, N >> 2) + act(M, N & 3)


def trace(M):
    return (M >> 3) ^ (M & 1)


def det(M):
    return int(bool(M >> 2) and bool(M & 3) and (M >> 2) != (M & 3))


def inverse(M):
    assert det(M)
    return next(N for N in range(16) if mul(M, N) == 9)


def step(flags, P, M):
    """Take the first two independent columns and eliminate the others."""
    fixed = iter(P)
    fresh = iter(((2, M >> 2), (1, M & 3)))
    cols = [next(fresh) if a else (0, next(fixed)) for a in flags]
    pivot = []
    remainder = []
    for j, (v, u) in enumerate(cols):
        if u and (not pivot or len(pivot) == 1 and u != cols[pivot[0]][1]):
            pivot.append(j)
        else:
            # Solve in the prior pivot span, including the empty span.
            for choice in product(range(2), repeat=len(pivot)):
                s, t = v, u
                for i, used in zip(pivot, choice):
                    if used:
                        s ^= cols[i][0]
                        t ^= cols[i][1]
                if not t:
                    remainder.append(s)
                    break
    i, j = pivot
    assert det(4 * remainder[0] + remainder[1])
    D1 = mul(4 * cols[i][0] + cols[j][0], inverse(4 * cols[i][1] + cols[j][1]))
    return (i, j), int(remainder[0] == cols[i][1]), D1


@cache
def laws(flags, equal, c, t, nonscalar):
    """Each option fixes the unrecorded orientation, matrix and offset
    BEFORE summing over the eight choices of M in the affine trace plane.
    Matrix K is recorded modulo scalars, so take its top left entry zero.
    Conjugation by the fresh low basis preserves trace, determinant and
    whether K is scalar. The two fresh low columns may be normalized to I.
    """
    rules = set()
    for P in permutations((1, 2, 3), 2):
        if (P[0] == 2) != equal:
            continue
        rows = [(M, *step(flags, P, M)) for M in range(16) if trace(M) == c]
        for K in range(8):
            if bool(K) != nonscalar:
                continue
            for offset in range(2):
                law = Counter()
                for M, pivot, eq1, D1 in rows:
                    c1 = offset ^ trace(mul(K, M)) ^ (t * det(M))
                    K1 = K ^ (t * M) ^ (c1 * D1)
                    z1 = int(K1 not in (0, 9))
                    law[pivot, eq1, c1, trace(D1), z1] += 1
                assert sum(law.values()) == 8
                rules.add(tuple(sorted(law.items())))
    return tuple(sorted(rules))


@cache
def update(s, pivot):
    return tuple(sorted((d + (2 if j in pivot else -2), j not in pivot)
                        for j, (d, _) in enumerate(s)))


@cache
def lower(s, equal, c, t, nonscalar, h):
    """Lower numerator in units of 8^(-h)."""
    if s[0][0] < -2*h or s[-1][0] > 3 + 2*h:
        return 0
    if h == 0:
        assert [d for d, _ in s] == [0, 1, 2, 3]
        return 1
    flags = tuple(a for _, a in s)
    return min(sum(count * lower(update(s, pivot), *bits, h-1)
                   for (pivot, *bits), count in law)
               for law in laws(flags, equal, c, t, nonscalar))


def states(delta):
    for degrees in combinations(range(-delta, 4+delta), 4):
        if sum(degrees) != 6 or len(set(d % 4 for d in degrees)) != 4:
            continue
        for ix in combinations(range(4), 2):
            yield tuple((d, j in ix) for j, d in enumerate(degrees))


def B(n):
    return prod(1 - Fraction(1, 2**j) for j in range(1, n+1))


def check(delta, h, finite=False):
    count = 0
    worst = 8**h
    for s in states(delta):
        for bits in product(range(2), repeat=4):
            count += 1
            worst = min(worst, lower(s, *bits, h))
    bound = Fraction(worst, 8**h)
    assert bound == Fraction(19, 64)
    # At s=2 all centered degrees are in [-4,7].
    retain = 1 if finite else 1 - Fraction(2, 2**delta)
    result = bound * retain
    threshold=6 if delta!=7 else 2*(h+2)
    assert result > B(threshold)
    print(f"Delta={delta}, h={h}, states={count}, worst={bound}, "
          f"unconditional Q >= {result} > B_{threshold}")


def exact_small():
    # Enumerate normalized binary series through r=7. The residue-zero
    # series is one. Bit j of the working tape is coefficient X_{k-j}.
    hits = [0]*8
    def visit(depth, tape, basis):
        n = 2*r
        mask = (1 << n) - 1
        for b in range(8):
            z = (tape << 4) | (8 if depth == 0 else 0) | b
            new = basis.copy()
            for row in ((z >> 1) & mask, z & mask):
                while row:
                    i = row.bit_length()-1
                    if not new[i]:
                        new[i] = row
                        break
                    row ^= new[i]
                if not row:
                    break
            else:
                if depth+1 == r:
                    hits[r] += 1
                else:
                    visit(depth+1, z, new)
    for r in range(1, 8):
        visit(0, 0, [0]*(2*r))
        Q = Fraction(hits[r], 8**r)
        assert Q > B(min(2*r,6))
        print(f"r={r}, Q={Q} > B_{min(2*r,6)}")


if __name__ == "__main__":
    exact_small()
    check(4, 6, finite=True)
    check(7, 7)
    check(8, 8)
    check(6, 7, finite=True)
    if "--wide" in sys.argv:
        check(12, 10)
