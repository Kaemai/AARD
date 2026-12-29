"""Exhaustive checks of the alternating-rank recurrence for square corners.

Run with Python 3.8 or later. No packages are required. Each enumeration
uses integer residues modulo a prime, including characteristic two.
The argument in the manuscript covers prime powers as well.

F(d,i,a;z) is the probability generating polynomial of the right nullity
of a uniform d-by-d matrix with prescribed alternating part on a leading
i-by-i square. The rank of the alternating part is 2*a.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product


# Each triple tests all adjacent pairs of possible alternating ranks.
CASES = (
    (2, 2, 2), (2, 3, 2), (2, 3, 3), (2, 4, 2), (2, 4, 3), (2, 4, 4),
    (3, 2, 2), (3, 3, 2), (3, 3, 3), (3, 4, 4),
    (5, 2, 2), (5, 3, 3),
)
enumerated = 0


def matrix_rank(matrix, q):
    """Rank by elimination over the prime field. Keep the input intact."""
    rows = [row.copy() for row in matrix]
    rank = 0
    for column in range(len(rows)):
        pivot = next((j for j in range(rank, len(rows)) if rows[j][column]), None)
        if pivot is None:
            continue
        rows[pivot], rows[rank] = rows[rank], rows[pivot]
        inverse = pow(rows[rank][column], -1, q)
        for j in range(rank + 1, len(rows)):
            multiple = rows[j][column] * inverse
            if multiple:
                rows[j] = [(u - multiple * v) % q for u, v in zip(rows[j], rows[rank])]
        rank += 1
    return rank


@lru_cache(maxsize=None)
def distribution(q, d, i, a):
    """Enumerate all free entries. Return coefficients from degree 0 to d."""
    global enumerated
    assert 0 <= 2 * a <= i <= d
    free = [(r, c) for r in range(d) for c in range(d) if r <= c or r >= i]
    counts = [0] * (d + 1)
    for values in product(range(q), repeat=len(free)):
        matrix = [[0] * d for _ in range(d)]
        for (r, c), value in zip(free, values):
            matrix[r][c] = value
            if r < c < i:
                # Inside the specified square, X-X^T equals a direct sum of
                # a copies of [[0,1],[-1,0]] followed by zero coordinates.
                block = int(r % 2 == 0 and r < 2 * a and c == r + 1)
                matrix[c][r] = (value - block) % q
        counts[d - matrix_rank(matrix, q)] += 1
    total = q ** (d * d - i * (i - 1) // 2)
    assert sum(counts) == total
    enumerated += total  # Each cached distribution is counted exactly once.
    return tuple(Fraction(n, total) for n in counts)


def check(q, d, i, a):
    """Compare both polynomials coefficient by coefficient with exact fractions."""
    f = distribution(q, d, i, a)
    g = distribution(q, d, i, a + 1)
    difference = tuple(u - v for u, v in zip(f, g))
    smaller = distribution(q, d - 2, i - 2, a)
    expected = [Fraction(0)] * (d + 1)
    # q^(-2(d-i+1+a)) (1-z)(1-z/q) F(d-2,i-2,a;z/q^2).
    for j, mass in enumerate(smaller):
        scale = mass / q ** (2 * (d - i + 1 + a + j))
        expected[j] += scale
        expected[j + 1] -= scale * (1 + Fraction(1, q))
        expected[j + 2] += scale / q
    if difference != tuple(expected):
        raise AssertionError((q, d, i, a, difference, expected))
    assert difference[0] > 0
    assert sum(difference) == 0
    assert sum(value * q ** j for j, value in enumerate(difference)) == 0
    return difference


if __name__ == "__main__":
    comparisons = 0
    coefficients = 0
    print("q  d  i  a    coefficients of F_a - F_(a+1), ascending powers of z")
    for q, d, i in CASES:
        for a in range(i // 2):
            delta = check(q, d, i, a)
            print(q, d, i, a, "  " + ", ".join(map(str, delta)), sep="  ")
            comparisons += 1
            coefficients += len(delta)
    print("Distinct distributions enumerated:", distribution.cache_info().misses)
    print("Matrices enumerated, including empty matrices:", enumerated)
    print("Polynomial identities passed:", comparisons)
    print("Coefficients compared:", coefficients)
    print("All constant differences positive. All differences vanish at 1 and q.")
