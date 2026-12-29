#!/usr/bin/env python3
"""Exact checks of the word family over F_2, F_3 and F_5. Python 3.10+.

Construct the actual coefficient matrices. Compute formal response ranks
by sparse coefficient recursion, avoiding evaluation of formal identities
on small fields. Exhaust all normalized homogeneous combinations over F_2
and F_3. Separately test selected affine determinants over F_5. These
checks do not replace the proofs of irreducibility or any uniform bound.
"""

from itertools import product
from math import prod
from random import Random


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def pencil(m, word):
    """Indices are zero-based except for variable names and word letters."""
    require(m >= 6 and m % 2 == 0, m)
    require(set(word) == set(range(3, m + 1)) and word[-1] == m, word)
    h, d, length = m - 1, m // 2, len(word)
    n = h + length + 3
    u, v, c, z = h, h + 1, h + 2, n - 1
    A = [[[0] * n for _ in range(n)] for _ in range(m + 1)]
    for j in range(n - 1):
        A[0][j][j] = 1
    for j in range(1, d + 1):
        for a in range(h - j):
            A[j][a + j][a] = 1
            A[d + j][a][a + j] = 1
    A[1][0][v], A[2][0][u] = 1, -1
    A[1][u][z], A[2][v][z], A[1][c][v] = 1, 1, 1
    for j, label in enumerate(word):
        A[label][c + j + 1][c + j] = 1
    for j in range(h):
        A[j + 1][z][j] = 1
    return A


def eliminate(matrix, p):
    """Return rank and determinant mod p, or None for nonsquare determinant."""
    a = [[x % p for x in row] for row in matrix]
    nr, nc = len(a), len(a[0])
    rank, det = 0, 1
    for j in range(nc):
        if rank == nr:
            break
        t = next((i for i in range(rank, nr) if a[i][j]), None)
        if t is None:
            continue
        if t != rank:
            a[t], a[rank] = a[rank], a[t]
            det = -det
        row = a[rank]
        det = det * row[j] % p
        inv = pow(row[j], -1, p)
        for i in range(rank + 1, nr):
            if a[i][j]:
                mult = a[i][j] * inv % p
                a[i] = [(b - mult * c) % p for b, c in zip(a[i], row)]
        rank += 1
    return rank, (det if rank == nr else 0) if nr == nc else None


def response(A, p):
    """Compute q=e_z-P sum_i y_i A_i q and stack the blocks y_i A_i q.

    The projection P zeros the last coordinate. Injective left rank
    factors identify state blocks with the images of the directions.
    """
    n, m = len(A[0]), len(A) - 1
    layer = {(0,) * m: [0] * (n - 1) + [1]}
    response_rows = []
    for step in range(n + 1):
        if not layer:
            return response_rows
        blocks, following = {}, {}
        for alpha, q in layer.items():
            for i, matrix in enumerate(A[1:]):
                value = [sum(x * y for x, y in zip(row, q)) % p for row in matrix]
                if not any(value):
                    continue
                beta = alpha[:i] + (alpha[i] + 1,) + alpha[i + 1:]
                blocks.setdefault(beta, [0] * (n * m))[i*n:(i+1)*n] = value
                dest = following.setdefault(beta, [0] * n)
                for j in range(n - 1):
                    dest[j] = (dest[j] - value[j]) % p
        response_rows.extend(blocks.values())
        layer = {key: q for key, q in following.items() if any(q)}
    raise AssertionError("Word-family response did not terminate")


def response_metrics(A, word, p):
    """Compute profile maxima by explicitly testing every label subset."""
    n, m = len(A[0]), len(A) - 1
    rows = response(A, p)
    r = eliminate(rows, p)[0]
    widths = [eliminate([row[i*n:(i+1)*n] for row in rows], p)[0]
              for i in range(m)]
    g = sum(w > 0 for w in widths)
    require((len(rows), r, g) == (len(word) + 3, len(word) + 3, m), (r, g))
    require(widths == [2, 2] + [word.count(i) for i in range(3, m + 1)], widths)
    profile = [0] * (max(widths) + 1)
    for mask in range(1 << m):
        outside = [j for j in range(m*n) if not mask >> (j // n) & 1]
        restricted = [[row[j] for j in outside] for row in rows]
        dim_inside = r - eliminate(restricted, p)[0]
        for d in range(len(profile)):
            profile[d] = max(profile[d], dim_inside - d * mask.bit_count())
    expected = [r, r - g] + [sum(max(0, w - d) for w in widths[2:])
                              for d in range(2, len(profile))]
    require(profile == expected, (profile, expected))
    return r, g, widths, profile


def sparse_matrix(matrix):
    return [(i, j, v) for i, row in enumerate(matrix)
            for j, v in enumerate(row) if v]


def checks(A, word, p):
    n, m = len(A[0]), len(A) - 1
    h = m - 1
    ranks = [eliminate(matrix, p)[0] for matrix in A]
    require(ranks[0] == n - 1, ranks[0])
    r, g, widths, profile = response_metrics(A, word, p)
    sparse = [sparse_matrix(matrix) for matrix in A]

    def combination(alpha):
        out = [[0] * n for _ in range(n)]
        for scalar, matrix in zip(alpha, sparse):
            if scalar:
                for i, j, val in matrix:
                    out[i][j] += scalar * val
        return out

    if p in (2, 3):
        # Nonzero direction vectors are normalized at their first nonzero entry.
        directions = ((0,) * i + (1,) + tail for i in range(m)
                      for tail in product(range(p), repeat=m - 1 - i))
        points = product(range(p), repeat=m)
        scope = "exhaustive"
    else:
        # Deterministic odd-field checks include many nonzero products.
        rng = Random(1000 * m + len(word))
        directions = [(1,) + tuple(rng.randrange(p) for _ in range(m-1))
                      for _ in range(64)]
        points = [tuple(rng.randrange(a, p) for _ in range(m))
                  for a in (0, 1) for _ in range(128)]
        scope = "sampled"
    min_dir, min_aff, count_dir, count_aff, full = n, n, 0, 0, 0
    for y in directions:
        t = eliminate(combination((0,) + y), p)[0]
        min_dir = min(min_dir, t)
        count_dir += 1
    for y in points:
        matrix = combination((1,) + y)
        rank, det = eliminate(matrix, p)
        det_h = eliminate([row[:h] for row in matrix[:h]], p)[1]
        expected = ((-1)**(len(word) - 1) * det_h * y[0] * y[1] *
                    prod(y[i-1] for i in word)) % p
        require(det == expected, (m, word, p, y, det, expected))
        require((rank == n) == (expected != 0), (y, rank))
        full += rank == n
        min_aff = min(min_aff, rank)
        count_aff += 1
    # For these test words the last label attains the least multiplicity.
    # The exact homogeneous minimum is then attained on the last direction.
    lower = h - m//2 + min(word.count(i) for i in range(3, m + 1))
    require(min(min_dir, min_aff) >= lower, (min_dir, min_aff, lower))
    if p in (2, 3):
        require(min_dir == ranks[-1] == lower, (min_dir, ranks, lower))
        require(count_dir == (p**m - 1) // (p - 1), count_dir)
        require(count_aff == p**m, count_aff)
    print(f"  F_{p}  {scope}    direction ranks {ranks[1:]}    sum(d_i-1)={sum(ranks[1:])-m}")
    print(f"    r={r}  g={g}  k={r-g}    widths {widths}    profile from d=0 {profile}")
    print(f"    direction tests {count_dir}, min rank {min_dir}    "
          f"affine tests {count_aff}, min rank {min_aff}, full rank {full}")
    return count_dir, count_aff


def main():
    totals = {p: [0, 0] for p in (2, 3, 5)}
    for m in (6, 8):
        simple = tuple(range(3, m+1))
        for name, word in (("single", simple), ("double", simple * 2),
                           ("mixed", simple[:-1] + (3, 4, 3, m))):
            A = pencil(m, word)
            print(f"m={m}  N={len(A[0])}  {name} word {word}")
            for p in totals:
                dirs, aff = checks(A, word, p)
                totals[p][0] += dirs
                totals[p][1] += aff
            print()
    for p, (dirs, aff) in totals.items():
        print(f"F_{p}: {dirs} direction tests and {aff} affine determinant tests")
    print("PASS")


if __name__ == "__main__":
    main()
