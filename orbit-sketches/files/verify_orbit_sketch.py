#!/usr/bin/env python3
"""
verify_orbit_sketch.py -- checks, by enumeration, of the results on random Krylov matrices (orbit sketches).

Plain Python 3, no packages.  For the cases it lists, each part enumerates every
seed (or every pair of seeds, or every sequence), tabulates what happens, and
compares the table with the stated formula or bound.  The enumeration never uses
the formula.  Parts A to H work over the prime fields F_2 to F_17 and over the
integers modulo N; part X repeats the main checks over F_4, F_8 and F_9.

    python3 verify_orbit_sketch.py            fixed random cases
    python3 verify_orbit_sketch.py 12345      other random cases

Notation.  Z is an n x n matrix over F_p, a seed s is a row vector, an input x is
a column vector, and the Krylov matrix O_m(Z, s), here called the orbit sketch,
has rows s, sZ, ..., sZ^(m-1).  The numbers of the results are those of version 3
of Orbit_sketch_proof.pdf ("Random Krylov matrices of a nonderogatory matrix").
Part L checks the lowest terms used in the first proof of Theorem 4.
"""
import sys, random, itertools
from math import comb, gcd
from fractions import Fraction

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 2026)
FAILURES = []


def report(label, text, cases, bad):
    print("%-4s %s: %d cases, mismatches: %d" % (label, text, cases, bad))
    if bad:
        FAILURES.append(label)


# ------------------------------------------------------------ linear algebra modulo a prime p
def ident(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mmul(A, B, p):
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(r, c)) % p for c in Bt] for r in A]


def vmat(s, A, p):                     # row vector times matrix
    return [sum(s[i] * A[i][j] for i in range(len(s))) % p for j in range(len(A[0]))]


def matv(A, x, p):                     # matrix times column vector
    return [sum(a * b for a, b in zip(r, x)) % p for r in A]


def dot(u, v, p):
    return sum(a * b for a, b in zip(u, v)) % p


def powers(Z, m, p):                   # [I, Z, ..., Z^(m-1)]
    out, P = [], ident(len(Z))
    for _ in range(m):
        out.append(P)
        P = mmul(P, Z, p)
    return out


def reduce_rows(M, p):
    """Gauss-Jordan elimination.  Returns (reduced rows, pivot columns)."""
    M = [list(r) for r in M]
    piv, r = [], 0
    for c in range(len(M[0]) if M else 0):
        i0 = next((i for i in range(r, len(M)) if M[i][c] % p), None)
        if i0 is None:
            continue
        M[r], M[i0] = M[i0], M[r]
        inv = pow(M[r][c], -1, p)
        M[r] = [(v * inv) % p for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] % p:
                f = M[i][c]
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    return M, piv


def rank(M, p):
    return len(reduce_rows(M, p)[1])


def det(M, p):
    M = [list(r) for r in M]
    n, d = len(M), 1
    for c in range(n):
        i0 = next((i for i in range(c, n) if M[i][c] % p), None)
        if i0 is None:
            return 0
        if i0 != c:
            M[c], M[i0] = M[i0], M[c]
            d = -d
        d = d * M[c][c] % p
        inv = pow(M[c][c], -1, p)
        for i in range(c + 1, n):
            if M[i][c] % p:
                f = M[i][c] * inv % p
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[c])]
    return d % p


def inverse(M, p):
    n = len(M)
    R, piv = reduce_rows([list(M[i]) + ident(n)[i] for i in range(n)], p)
    return [r[n:] for r in R]


def solve(cols, target, p):
    """y with sum_j y[j] * cols[j] = target, or None if there is none."""
    k = len(cols)
    R, piv = reduce_rows([[cols[j][i] for j in range(k)] + [target[i]] for i in range(len(target))], p)
    if k in piv:
        return None
    y = [0] * k
    for i, c in enumerate(piv):
        y[c] = R[i][k]
    return y


def min_relation(vecs, p):
    """The monic polynomial c (lowest coefficient first) of least degree with sum_j c[j] vecs[j] = 0."""
    for d in range(len(vecs)):
        y = solve(vecs[:d], vecs[d], p)
        if y is not None:
            return [(-v) % p for v in y] + [1]
    raise ValueError("no relation")


def random_matrix(n, p):
    return [[rng.randrange(p) for _ in range(n)] for _ in range(n)]


def random_invertible(n, p):
    while True:
        M = random_matrix(n, p)
        if det(M, p):
            return M


def all_matrices(n, p):
    for e in itertools.product(range(p), repeat=n * n):
        yield [list(e[i * n:(i + 1) * n]) for i in range(n)]


def all_vectors(n, p):
    return [list(v) for v in itertools.product(range(p), repeat=n)]


def subspaces(n, k, p):
    """Every k-dimensional subspace of F_p^n once, as k basis vectors in reduced echelon form."""
    for piv in itertools.combinations(range(n), k):
        free = [(i, j) for i in range(k) for j in range(piv[i] + 1, n) if j not in piv]
        for vals in itertools.product(range(p), repeat=len(free)):
            B = [[0] * n for _ in range(k)]
            for i in range(k):
                B[i][piv[i]] = 1
            for (i, j), v in zip(free, vals):
                B[i][j] = v
            yield B


# ------------------------------------------------------------ polynomials over F_p, lowest coefficient first
def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def padd(a, b, p):
    n = max(len(a), len(b))
    return trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)])


def pmul(a, b, p):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    return trim(out)


def pdivmod(a, b, p):
    a = list(a)
    q = [0] * max(len(a) - len(b) + 1, 0)
    inv = pow(b[-1], -1, p)
    for i in range(len(a) - len(b), -1, -1):
        f = a[i + len(b) - 1] * inv % p
        q[i] = f
        if f:
            for j, y in enumerate(b):
                a[i + j] = (a[i + j] - f * y) % p
    return trim(q), trim(a)


def pgcd(a, b, p):                     # monic; gcd(0, b) is b made monic
    a, b = trim(a), trim(b)
    while b:
        a, b = b, pdivmod(a, b, p)[1]
    if a:
        inv = pow(a[-1], -1, p)
        a = [(v * inv) % p for v in a]
    return a


def monic(d, p):
    for low in itertools.product(range(p), repeat=d):
        yield list(low) + [1]


def monic_divisors(f, p, below=None):
    top = len(f) - 1 if below is None else min(len(f) - 1, below - 1)
    return [g for d in range(top + 1) for g in monic(d, p) if not pdivmod(f, g, p)[1]]


def factor_degrees(f, p):
    """Degrees of the distinct irreducible factors of a monic polynomial, by trial division."""
    f, out, d = trim(f), [], 1
    while len(f) - 1 >= 2 * d:
        for g in monic(d, p):
            hit = False
            while True:
                q, r = pdivmod(f, g, p)
                if r:
                    break
                f, hit = q, True
            if hit:
                out.append(d)
        d += 1
    if len(f) - 1 >= 1:
        out.append(len(f) - 1)
    return out


def irreducibles(d, p):
    return [g for g in monic(d, p) if factor_degrees(g, p) == [d]]


def coprime_count(h, p):
    """Number of polynomials of degree below deg h that are coprime to h, counted one by one."""
    return sum(1 for u in itertools.product(range(p), repeat=len(h) - 1) if pgcd(list(u), h, p) == [1])


def pdet(M, p):                        # determinant of a matrix of polynomials
    if not M:
        return [1]
    out = []
    for j, e in enumerate(M[0]):
        if e:
            term = pmul(e, pdet([r[:j] + r[j + 1:] for r in M[1:]], p), p)
            out = padd(out, [(-v) % p for v in term] if j % 2 else term, p)
    return out


def charpoly(Z, p):
    n = len(Z)
    return pdet([[trim([(-Z[i][j]) % p, int(i == j)]) for j in range(n)] for i in range(n)], p)


def minpoly(Z, p):
    return min_relation([[v for r in P for v in r] for P in powers(Z, len(Z) + 1, p)], p)


def companion_T(g, p):
    """Transpose of the companion matrix of the monic polynomial g.  Then e_1 Z^j = e_(j+1)."""
    n = len(g) - 1
    C = [[int(i == j + 1) if j < n - 1 else (-g[i]) % p for j in range(n)] for i in range(n)]
    return [list(r) for r in zip(*C)]


def direct_sum(blocks):
    n = sum(len(b) for b in blocks)
    Z, o = [[0] * n for _ in range(n)], 0
    for b in blocks:
        for i, r in enumerate(b):
            Z[o + i][o:o + len(b)] = r
        o += len(b)
    return Z


def conjugate(Z, p):
    P = random_invertible(len(Z), p)
    return mmul(mmul(P, Z, p), inverse(P, p), p)


def sample(items, k):
    items = list(items)
    return items if len(items) <= k else rng.sample(items, k)


def structured(n, p):
    """A matrix of a special shape: shift, cyclic shift, Jordan block, companion, diagonal, or repeated blocks."""
    kind = rng.randrange(6)
    if kind == 0:
        return companion_T([0] * n + [1], p)
    if kind == 1:
        return companion_T([p - 1] + [0] * (n - 1) + [1], p)
    if kind == 2:
        a = rng.randrange(p)
        return [[a * int(i == j) + int(j == i + 1) for j in range(n)] for i in range(n)]
    if kind == 3:
        return companion_T([rng.randrange(p) for _ in range(n)] + [1], p)
    if kind == 4:
        vals = rng.sample(range(p), n) if p >= n else [rng.randrange(p) for _ in range(n)]
        return [[vals[i] * int(i == j) for j in range(n)] for i in range(n)]
    g = [rng.randrange(p) for _ in range(n // 2)] + [1]
    return conjugate(direct_sum([companion_T(g, p)] * 2 + [[[rng.randrange(p)]]] * (n % 2)), p)


def some_nonderogatory(n, p):
    """A random nonderogatory matrix, or one of a special shape."""
    while True:
        Z = random_matrix(n, p) if rng.random() < 0.5 else structured(n, p)
        if len(minpoly(Z, p)) - 1 == n:
            return Z


# ------------------------------------------------------------ A. separation and readout (Propositions 1 and 2, Corollary 3)
def part_A():
    sets = [(2, list(all_matrices(2, 2))), (3, list(all_matrices(2, 3))),
            (5, sample(all_matrices(2, 5), 160)), (7, sample(all_matrices(2, 7), 20)),
            (2, list(all_matrices(3, 2))), (3, [random_matrix(3, 3) for _ in range(50)]),
            (2, [random_matrix(4, 2) for _ in range(40)]), (3, [random_matrix(4, 3) for _ in range(5)]),
            (2, [random_matrix(5, 2) for _ in range(10)]),
            (2, [conjugate(direct_sum([companion_T([1, 1, 1], 2)] * 2), 2) for _ in range(6)]),
            (3, [companion_T(g, 3) for g in irreducibles(3, 3)]),
            (2, [companion_T(g, 2) for g in irreducibles(5, 2)]),
            (2, [structured(n, 2) for n in (3, 4, 5) for _ in range(8)]),
            (3, [structured(3, 3) for _ in range(12)]), (5, [structured(3, 5) for _ in range(3)])]
    c1 = c2 = c3 = c4 = c5 = 0
    b1 = b2 = b3 = b4 = b5 = 0
    for p, mats in sets:
        for Z in mats:
            n = len(Z)
            Zp = powers(Z, 2 * n + 1, p)
            least = min(factor_degrees(charpoly(Z, p), p))
            for x in all_vectors(n, p):
                kry = [matv(P, x, p) for P in Zp]
                mu = min_relation(kry[:n + 1], p)
                d = len(mu) - 1
                tally_v, tally_mu = {}, {}
                tally_out = [dict() for _ in range(n + 2)]
                for s in all_vectors(n, p):
                    a = [dot(s, w, p) for w in kry]
                    for m in range(1, n + 2):
                        key = tuple(a[:m])
                        tally_out[m][key] = tally_out[m].get(key, 0) + 1
                    # Proposition 2: the numerator v, and the expansion of v / mu_x in powers of 1/z
                    v = [sum(mu[i + j + 1] * a[i] for i in range(d - j)) % p for j in range(d)]
                    b = []
                    for i in range(2 * n + 1):
                        top = v[d - 1 - i] if i < d else 0
                        b.append((top - sum(mu[d - j] * b[i - j] for j in range(1, min(i, d) + 1))) % p)
                    c3 += 1
                    b3 += b != a
                    tally_v[tuple(v)] = tally_v.get(tuple(v), 0) + 1
                    deg_v = len(trim(v)) - 1
                    b3 += any((not any(a[:m])) != (deg_v < d - m) for m in range(1, d + 1))
                    mu_a = min_relation([a[j:j + d] for j in range(d + 1)], p)
                    b3 += mu_a != pdivmod(mu, pgcd(v, mu, p), p)[0]
                    tally_mu[tuple(mu_a)] = tally_mu.get(tuple(mu_a), 0) + 1
                b3 += not (len(tally_v) == p ** d and set(tally_v.values()) == {p ** (n - d)})
                for m in range(1, n + 2):          # Proposition 1 (i)
                    c1 += 1
                    e = min(m, d)
                    b1 += tally_out[m].get((0,) * m, 0) != p ** (n - e)
                    b1 += not (len(tally_out[m]) == p ** e and set(tally_out[m].values()) == {p ** (n - e)})
                    if any(x) and least >= m:      # Proposition 1 (ii)
                        c2 += 1
                        b2 += not (d >= m and tally_out[m][(0,) * m] == p ** (n - m))
                divs = monic_divisors(mu, p)       # Proposition 2 (5)
                c4 += 1
                b4 += set(tally_mu) != {tuple(h) for h in divs}
                b4 += any(tally_mu.get(tuple(h), 0) != coprime_count(h, p) * p ** (n - d) for h in divs)
                if any(x):                         # Corollary 3, item 1
                    m0 = min(factor_degrees(mu, p))
                    c5 += 1
                    b5 += Fraction(tally_mu[tuple(mu)], p ** n) < 1 - Fraction(d, m0) / p ** m0
    report("A1a", "Proposition 1 (i), zero output for p^(n - min(m, d_x)) seeds, outputs uniform on the image", c1, b1)
    report("A1b", "Proposition 1 (ii), exact separation when no factor has degree below m", c2, b2)
    report("A2a", "Proposition 2 (1)-(4), generating function (series, uniform numerator, order of vanishing, minimal polynomial)", c3, b3)
    report("A2b", "Proposition 2 (5), readout law: mu_a = h for Phi(h) p^(n-d) seeds", c4, b4)
    report("A3a", "Corollary 3 (1), readout bound 1 - (d/m) q^-m", c5, b5)
    c = bad = 0
    for p, n in [(2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 1), (3, 2), (3, 3), (3, 4), (5, 1),
                 (5, 2), (5, 3), (7, 1), (7, 2), (11, 1), (11, 2), (13, 2)]:
        c += 1                                     # Corollary 3, item 2: the mean is exactly 1 - 1/p
        bad += sum(coprime_count(g, p) for g in monic(n, p)) != (p - 1) * p ** (2 * n - 1)
    report("A3b", "Corollary 3 (2), mean acceptance over all monic g of degree n is 1 - 1/q", c, bad)


# ------------------------------------------------------------ B. minors as polynomials in the seed (Theorems 4 and 5)
def lf_det(M, n, p):
    """Determinant of a square matrix of linear forms in s_1, ..., s_n, as {exponents: coefficient}."""
    if not M:
        return {(0,) * n: 1}
    out = {}
    for j, form in enumerate(M[0]):
        if not any(form):
            continue
        sub = lf_det([r[:j] + r[j + 1:] for r in M[1:]], n, p)
        sign = -1 if j % 2 else 1
        for mono, c in sub.items():
            for i, f in enumerate(form):
                if f:
                    key = mono[:i] + (mono[i] + 1,) + mono[i + 1:]
                    out[key] = (out.get(key, 0) + sign * c * f) % p
    return {m: c for m, c in out.items() if c}


def sketch_forms(Z, k, p):
    """Entry (j, col) of O_k(Z, s) as a linear form in s: the coefficient of s_i is (Z^j)[i][col]."""
    n = len(Z)
    return [[[P[i][col] for i in range(n)] for col in range(n)] for P in powers(Z, k, p)]


def part_B():
    sets = [(2, list(all_matrices(2, 2))), (3, list(all_matrices(2, 3))), (5, list(all_matrices(2, 5))),
            (7, list(all_matrices(2, 7))), (2, list(all_matrices(3, 2))),
            (3, sample(all_matrices(3, 3), 2500)), (5, [random_matrix(3, 5) for _ in range(400)]),
            (7, [random_matrix(3, 7) for _ in range(150)]), (2, [random_matrix(4, 2) for _ in range(500)]),
            (3, [random_matrix(4, 3) for _ in range(200)]), (5, [random_matrix(4, 5) for _ in range(40)]),
            (2, [random_matrix(5, 2) for _ in range(40)]), (3, [random_matrix(5, 3) for _ in range(8)]),
            (2, [conjugate(direct_sum([companion_T([1, 1, 1], 2), companion_T([1, 1], 2), [[1]]]), 2)
                 for _ in range(10)]),
            (3, [conjugate(direct_sum([companion_T([1, 0, 1], 3), [[2]], [[2]]]), 3) for _ in range(10)]),
            (2, [structured(n, 2) for n in (3, 4, 5, 6) for _ in range(12)]),
            (3, [structured(n, 3) for n in (3, 4, 5) for _ in range(12)]),
            (5, [structured(n, 5) for n in (3, 4, 5) for _ in range(8)]),
            (7, [structured(n, 7) for n in (3, 4) for _ in range(8)])]
    c6 = b6 = c7 = b7 = c8 = b8 = nonder = der = 0
    for p, mats in sets:
        for Z in mats:
            n = len(Z)
            dmin = len(minpoly(Z, p)) - 1
            nonder += dmin == n
            der += dmin < n
            for k in range(1, (n if n <= 5 else 4) + 1):      # orders up to 4 when n = 6
                F = sketch_forms(Z, k, p)
                minors = [lf_det([[F[j][c] for c in J] for j in range(k)], n, p)
                          for J in itertools.combinations(range(n), k)]
                if dmin == n:                       # Theorem 4: the minors are linearly independent
                    monos = sorted(set().union(*minors))
                    c6 += 1
                    b6 += rank([[m.get(t, 0) for t in monos] for m in minors], p) != comb(n, k)
                    for _ in range(2):              # Theorem 5 (i): nonzero, homogeneous of degree k
                        while True:
                            B = [[rng.randrange(p) for _ in range(k)] for _ in range(n)]
                            if rank(B, p) == k:
                                break
                        G = [[[sum(F[j][col][i] * B[col][b] for col in range(n)) % p for i in range(n)]
                              for b in range(k)] for j in range(k)]
                        poly = lf_det(G, n, p)
                        c7 += 1
                        b7 += not (poly and all(sum(t) == k for t in poly))
                elif k == dmin + 1:                 # Theorem 5 (ii): every minor is the zero polynomial
                    c8 += 1
                    b8 += any(minors)
    report("B4", "Theorem 4, the C(n,k) minors of O_k(Z, s) are independent (%d nonderogatory Z)" % nonder, c6, b6)
    report("B5a", "Theorem 5 (i), det(O_k(Z, s) B) is nonzero and homogeneous of degree k", c7, b7)
    report("B5b", "Theorem 5 (ii), all minors of order deg(min. poly.) + 1 vanish (%d derogatory Z)" % der, c8, b8)


# ------------------------------------------------------------ pairs of seeds: the two-sided matrix
def bad_pairs(Z, Z2, A, r, p, S=None, each=False):
    """Number of pairs (s, s') with entries in S for which some leading minor of order 1..r of
    O_n(Z, s) A O_n(Z', s')^T vanishes.  With each=True: the list of counts for the single orders."""
    n = len(Z)
    seeds = all_vectors(n, p) if S is None else [list(v) for v in itertools.product(S, repeat=n)]
    Zp, Z2p = powers(Z, r, p), powers(Z2, r, p)
    left = [mmul([vmat(s, P, p) for P in Zp], A, p) for s in seeds]
    right = [[vmat(s, P, p) for P in Z2p] for s in seeds]
    some, single = 0, [0] * r
    for L in left:
        for R in right:
            M = [[dot(u, v, p) for v in R] for u in L]
            zero = [det([row[:i] for row in M[:i]], p) == 0 for i in range(1, r + 1)]
            some += any(zero)
            for i in range(r):
                single[i] += zero[i]
    return single if each else some


def matrix_of_rank(n, r, p):
    while True:
        A = mmul(mmul(random_invertible(n, p), [[int(i == j and i < r) for j in range(n)] for i in range(n)], p),
                 random_invertible(n, p), p)
        if rank(A, p) == r:
            return A


def random_nonderogatory(n, p):
    while True:
        Z = random_matrix(n, p)
        if len(minpoly(Z, p)) - 1 == n:
            return Z


def part_C():
    c = bad = 0                                    # Theorem 5 (i) with seed entries from a set S
    for p, n, S, reps in [(5, 3, None, 60), (7, 3, None, 30), (7, 3, [0, 1, 2, 4], 40), (11, 3, [1, 2, 3, 5, 8], 30),
                          (5, 4, None, 12), (7, 4, [0, 3, 5], 20), (3, 4, None, 30), (2, 5, None, 30),
                          (13, 2, None, 30), (13, 3, [2, 3, 5, 7, 11], 20)]:
        vals = list(range(p)) if S is None else S
        seeds = [list(v) for v in itertools.product(vals, repeat=n)]
        for _ in range(reps):
            Z, k = some_nonderogatory(n, p), rng.randrange(1, n + 1)
            Zp = powers(Z, k, p)
            while True:
                W = [[rng.randrange(p) for _ in range(n)] for _ in range(k)]
                if rank(W, p) == k:
                    break
            zero = sum(1 for s in seeds if det([[dot(vmat(s, P, p), w, p) for w in W] for P in Zp], p) == 0)
            c += 1
            bad += zero * len(vals) > k * len(vals) ** n
    report("C5", "Theorem 5 (i), at most k/|S| of the seeds with entries in S fail on a subspace", c, bad)
    c = bad = 0                                    # the diagonal example: the bound k/q is nearly attained
    for p, n in [(5, 3), (5, 4), (7, 3), (7, 4), (11, 3), (13, 3)]:
        for _ in range(8):
            lam = rng.sample(range(p), n)
            Z = [[lam[i] * int(i == j) for j in range(n)] for i in range(n)]
            k = rng.randrange(1, n + 1)
            W = [[int(t == i) for t in range(n)] for i in sorted(rng.sample(range(n), k))]
            Zp = powers(Z, k, p)
            zero = sum(1 for s in all_vectors(n, p) if det([[dot(vmat(s, P, p), w, p) for w in W] for P in Zp], p) == 0)
            c += 1
            bad += zero != p ** n - (p - 1) ** k * p ** (n - k)
    report("C5r", "Remark 3, diagonal Z: exactly 1 - (1 - 1/q)^k of the seeds fail", c, bad)
    c = bad = 0
    plan = [(7, 2, 1, None, 40), (7, 2, 2, None, 40), (7, 2, 1, [1, 2, 3, 4, 5], 40), (5, 2, 1, None, 60),
            (5, 2, 1, [0, 1, 3], 60), (11, 2, 2, None, 10), (11, 2, 2, [1, 2, 3, 5, 7, 8, 10], 20),
            (13, 2, 2, None, 4), (5, 3, 1, None, 8), (7, 3, 2, None, 2), (3, 3, 1, None, 80), (3, 4, 1, None, 8),
            (7, 3, 1, [0, 1, 2], 20), (11, 3, 1, [1, 3, 4, 5, 9], 6), (17, 2, 2, [0, 1, 2, 3, 4, 5, 6, 7, 8], 6)]
    for p, n, r, S, reps in plan:
        size = p if S is None else len(S)
        for _ in range(reps):
            Z, Z2, A = some_nonderogatory(n, p), some_nonderogatory(n, p), matrix_of_rank(n, r, p)
            c += 1
            bad += bad_pairs(Z, Z2, A, r, p, S) * size > r * (r + 1) * size ** (2 * n)
    report("C6", "Theorem 6, at most r(r+1)/|S| of the seed pairs give a vanishing leading minor", c, bad)


# ------------------------------------------------------------ D. counting bounds (Theorems 7 and 8)
def weight(Z, k, p):
    """Sum over the nonzero polynomials c of degree below k of p^(dim ker c(Z))."""
    n, Zp, tot = len(Z), powers(Z, k, p), 0
    for c in itertools.product(range(p), repeat=k):
        if any(c):
            M = [[sum(c[j] * Zp[j][a][b] for j in range(k)) % p for b in range(n)] for a in range(n)]
            tot += p ** (n - rank(M, p))
    return tot


def part_D():
    sets = [(2, list(all_matrices(2, 2))), (3, list(all_matrices(2, 3))), (5, list(all_matrices(2, 5))),
            (7, sample(all_matrices(2, 7), 150)), (2, list(all_matrices(3, 2))),
            (3, [random_matrix(3, 3) for _ in range(80)]), (5, [random_matrix(3, 5) for _ in range(10)]),
            (2, [random_matrix(4, 2) for _ in range(40)]), (3, [random_matrix(4, 3) for _ in range(5)]),
            (2, [random_matrix(5, 2) for _ in range(5)]),
            (3, [companion_T(g, 3) for g in irreducibles(3, 3)]),
            (2, [companion_T(g, 2) for g in irreducibles(4, 2) + irreducibles(5, 2)]),
            (2, [structured(n, 2) for n in (3, 4) for _ in range(10)]),
            (3, [structured(3, 3) for _ in range(12)]), (5, [structured(3, 5) for _ in range(6)])]
    c10 = b10 = c10d = b10d = c11 = b11 = 0
    for p, mats in sets:
        for Z in mats:
            n = len(Z)
            chi = charpoly(Z, p)
            nonder = len(minpoly(Z, p)) - 1 == n
            least = min(factor_degrees(chi, p))
            Zp = powers(Z, n, p)
            rows = [[vmat(s, P, p) for P in Zp] for s in all_vectors(n, p)]
            for k in range(1, n + 1):
                w = weight(Z, k, p)
                if nonder:      # dim ker c(Z) = deg gcd(c, chi), and the bound by divisors of chi
                    w_gcd = sum(p ** (len(pgcd(list(c), chi, p)) - 1)
                                for c in itertools.product(range(p), repeat=k) if any(c))
                    by_divisors = sum((p ** (k - (len(g) - 1)) - 1) * p ** (len(g) - 1 + n - k)
                                      for g in monic_divisors(chi, p, below=k))
                    c10d += 1
                    b10d += not (w == w_gcd and w * p ** (n - k) <= by_divisors)
                for W in subspaces(n, k, p):
                    bad_seeds = sum(1 for O in rows if det([[dot(O[j], w_, p) for w_ in W] for j in range(k)], p) == 0)
                    c10 += 1
                    b10 += (p - 1) * bad_seeds > p ** (n - k) * w
                    if least >= k:
                        c11 += 1
                        b11 += (p - 1) * bad_seeds > (p ** k - 1) * p ** (n - k)
    report("D7a", "Theorem 7 (i), (q-1) #bad seeds <= q^(n-k) sum_c q^(dim ker c(Z)), every Z, every subspace", c10, b10)
    report("D7b", "Theorem 7 (ii), nonderogatory Z: dim ker c(Z) = deg gcd(c, chi); bound by divisors of chi", c10d, b10d)
    report("D7c", "Theorem 7 (iii), no factor of degree below k: (q-1) #bad <= (q^k - 1) q^(n-k)", c11, b11)
    c12 = b12 = 0
    for p, n, reps in [(3, 2, 400), (5, 2, 100), (7, 2, 20), (2, 3, 400), (3, 3, 60), (2, 4, 80), (5, 3, 2)]:
        for _ in range(reps):
            Z, Z2 = [random_matrix(n, p) if rng.random() < 0.6 else structured(n, p) for _ in range(2)]
            r = rng.randrange(1, n + 1)
            single = bad_pairs(Z, Z2, matrix_of_rank(n, r, p), r, p, each=True)
            for k in range(1, r + 1):
                c12 += 1
                b12 += (p - 1) * single[k - 1] > p ** n * p ** (n - k) * (weight(Z, k, p) + weight(Z2, k, p))
    report("D8a", "Theorem 8 (i), two-sided bound for each leading minor, every pair of matrices", c12, b12)
    c13 = b13 = 0
    plan = [(5, 2, 1, 60), (7, 2, 1, 30), (7, 2, 2, 30), (11, 2, 1, 6), (11, 2, 2, 6), (13, 2, 2, 2), (5, 3, 1, 6),
            (7, 3, 2, 2)]
    for p, n, r, reps in plan:
        irr = irreducibles(n, p)
        for _ in range(reps):
            Z, Z2 = companion_T(rng.choice(irr), p), conjugate(companion_T(rng.choice(irr), p), p)
            if r == 1 and rng.random() < 0.3:      # a scalar matrix: derogatory, and no factor of degree below 1
                Z = [[3 * int(i == j) for j in range(n)] for i in range(n)]
            A = matrix_of_rank(n, rng.randrange(r, n + 1), p)
            c13 += 1
            b13 += (p - 1) * bad_pairs(Z, Z2, A, r, p) > 2 * r * p ** (2 * n)
    report("D8b", "Theorem 8 (ii), linear bound 2r/(q-1) for matrices without small factors", c13, b13)


# ------------------------------------------------------------ E. the exact benchmark (Proposition 9)
def part_E():
    c = bad = 0
    for p, r in [(2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (3, 1), (3, 2), (3, 3), (3, 4), (5, 1), (5, 2), (5, 3),
                 (5, 4), (7, 1), (7, 2), (7, 3), (11, 1), (11, 2), (11, 3), (13, 2), (17, 2)]:
        good = sum(1 for a in itertools.product(range(p), repeat=2 * r - 1)
                   if all(det([[a[u + v] for v in range(j)] for u in range(j)], p) for j in range(1, r + 1)))
        c += 1
        bad += good != (p - 1) ** r * p ** (r - 1)
    report("E9a", "Proposition 9, all Hankel minors of order 1..r nonzero for (q-1)^r q^(r-1) sequences", c, bad)
    c = bad = 0
    for p, n, r in [(2, 3, 1), (2, 3, 2), (3, 3, 1), (3, 3, 2), (2, 5, 3), (5, 3, 2), (2, 4, 2), (2, 7, 4), (3, 5, 3),
                    (7, 3, 2), (3, 4, 2), (2, 6, 3), (5, 2, 1), (11, 2, 1), (2, 5, 2), (3, 3, 2), (5, 3, 1)]:
        Z = companion_T(rng.choice(irreducibles(n, p)), p)
        Zp = powers(Z, 2 * r - 1, p)
        good = 0
        for x in all_vectors(n, p):
            kry = [matv(P, x, p) for P in Zp]
            for s in all_vectors(n, p):
                a = [dot(s, w, p) for w in kry]
                good += all(det([[a[u + v] for v in range(j)] for u in range(j)], p) for j in range(1, r + 1))
        c += 1
        bad += good != (p ** n - 1) * p ** (n - r) * (p - 1) ** r
    report("E9b", "instance with Krylov matrices, irreducible characteristic polynomial, 2r - 1 <= n: success for (q^n - 1) q^(n-r) (q-1)^r pairs", c, bad)
    Z, x, p = [[int(i == j) * i for j in range(4)] for i in range(4)], [1, 1, 1, 1], 5
    kry = [matv(P, x, p) for P in powers(Z, 5, p)]
    good = 0
    for s in all_vectors(4, p):
        a = [dot(s, w, p) for w in kry]
        good += all(det([[a[u + v] for v in range(j)] for u in range(j)], p) for j in range(1, 4))
    report("E9c", "outside that range: q = 5, n = 4, Z = diag(0,1,2,3), x = (1,1,1,1), r = 3 gives 296 of 625", 1,
           int(good != 296))


# ------------------------------------------------------------ F. exact injectivity on a subspace (Proposition 10)
def part_F():
    sets = [(2, list(all_matrices(2, 2))), (3, list(all_matrices(2, 3))), (5, sample(all_matrices(2, 5), 40)),
            (2, sample(all_matrices(3, 2), 200)), (3, [random_matrix(3, 3) for _ in range(12)]),
            (2, [random_matrix(4, 2) for _ in range(10)]), (2, [structured(n, 2) for n in (3, 4) for _ in range(8)]),
            (3, [structured(3, 3) for _ in range(6)])]
    c = bad = 0
    for p, mats in sets:
        for Z in mats:
            n = len(Z)
            Zp = powers(Z, n, p)
            rows = [[vmat(s, P, p) for P in Zp] for s in all_vectors(n, p)]
            for m in range(1, n + 1):
                for k in range(1, n + 1):
                    for W in sample(subspaces(n, k, p), 12):
                        inj = sum(1 for O in rows if rank([[dot(O[j], w, p) for w in W] for j in range(m)], p) == k)
                        total = 0
                        for j in range(k + 1):
                            for U in subspaces(k, j, p):          # subspaces of W, in coordinates
                                vecs = [[sum(u[i] * W[i][t] for i in range(k)) % p for t in range(n)] for u in U]
                                D = rank([matv(Zp[i], v, p) for v in vecs for i in range(m)], p) if j else 0
                                total += (-1) ** j * p ** comb(j, 2) * p ** (n - D)
                        c += 1
                        bad += inj != total
    report("F10", "Proposition 10, number of seeds injective on W equals the alternating sum over subspaces of W", c, bad)


# ------------------------------------------------------------ G. the law modulo N (Proposition 11)
def det_int(M):
    if not M:
        return 1
    return sum((-1) ** j * M[0][j] * det_int([r[:j] + r[j + 1:] for r in M[1:]]) for j in range(len(M)) if M[0][j])


def invariant_factors(K):
    """Invariant factors of an integer matrix, from the gcds of its minors."""
    n, m = len(K), len(K[0])
    out, prev = [], 1
    for i in range(1, min(n, m) + 1):
        g = 0
        for R in itertools.combinations(range(n), i):
            for C in itertools.combinations(range(m), i):
                g = gcd(g, det_int([[K[a][b] for b in C] for a in R]))
        if g == 0:
            return out + [0] * (min(n, m) - i + 1)
        out.append(g // prev)
        prev = g
    return out


def part_G():
    c = bad = 0
    for N, n, reps in [(4, 2, 80), (6, 2, 80), (8, 2, 60), (9, 2, 60), (10, 2, 40), (12, 2, 60), (15, 2, 30), (16, 2, 30),
                       (18, 2, 20), (25, 2, 12), (27, 2, 10), (30, 2, 8), (4, 3, 60), (6, 3, 30), (8, 3, 12), (9, 3, 8),
                       (4, 4, 6)]:
        for _ in range(reps):
            Z = [[rng.randrange(N) for _ in range(n)] for _ in range(n)]
            x = [rng.randrange(N) for _ in range(n)]
            if rng.random() < 0.4:                  # inputs divisible by a zero divisor
                f = rng.choice([d for d in range(2, N) if N % d == 0])
                x = [(f * v) % N for v in x]
            cols = [x]
            for _ in range(n):
                cols.append([sum(Z[i][j] * cols[-1][j] for j in range(n)) for i in range(n)])   # over the integers
            for m in range(1, n + 2):
                K = [[cols[j][i] for j in range(m)] for i in range(n)]
                tally = {}
                for s in itertools.product(range(N), repeat=n):
                    out = tuple(sum(s[i] * K[i][j] for i in range(n)) % N for j in range(m))
                    tally[out] = tally.get(out, 0) + 1
                expected = N ** (n - min(n, m))
                for sigma in invariant_factors(K):
                    expected *= gcd(sigma, N)
                c += 1
                bad += not (tally[(0,) * m] == expected and len(set(tally.values())) == 1)
    report("G11", "Proposition 11, modulo N: zero output for N^(n-min) prod gcd(sigma_i, N) seeds, outputs uniform", c, bad)


# ------------------------------------------------------------ H. repeated blocks and the design rule (Proposition 12 and Corollary 13)
def part_H():
    c1 = b1 = c2 = b2 = 0
    plan = [(2, [1, 1], 2), (2, [1, 1], 3), (2, [1, 1], 4), (2, [0, 1], 3), (3, [1, 1], 2), (3, [2, 1], 3),
            (5, [3, 1], 2), (5, [1, 1], 3), (7, [1, 1], 2), (7, [4, 1], 3), (11, [5, 1], 2),
            (2, [1, 1, 1], 2), (2, [1, 1, 1], 3), (2, [1, 1, 0, 1], 2), (3, [1, 0, 1], 2), (3, [2, 1, 1], 2),
            (3, [2, 2, 1], 2)]
    for p, g, copies in plan:
        mdeg = len(g) - 1
        Z = conjugate(direct_sum([companion_T(g, p)] * copies), p)
        n = len(Z)
        Zp = powers(Z, n + 1, p)
        rows = [[vmat(s, P, p) for P in Zp] for s in all_vectors(n, p)]
        for x in all_vectors(n, p):
            if any(x):
                for m in range(1, n + 2):
                    c1 += 1
                    b1 += sum(1 for O in rows if not any(dot(O[j], x, p) for j in range(m))) != p ** (n - min(m, mdeg))
        k = mdeg + 1
        for W in sample(subspaces(n, k, p), 40):
            c2 += 1
            b2 += any(det([[dot(O[j], w, p) for w in W] for j in range(k)], p) for O in rows)
    report("H12a", "Proposition 12 (1), repeated blocks: every nonzero input collides for q^(n - min(rows, m)) seeds", c1, b1)
    report("H12b", "Proposition 12 (2), repeated blocks: no seed is injective on a subspace of dimension m + 1", c2, b2)
    c = bad = 0
    for p, n in [(2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (3, 2), (3, 3), (3, 4), (5, 2), (5, 3), (7, 2), (7, 3),
                 (11, 2)]:
        for g in sample(monic(n, p), 40):
            Z = companion_T(g, p)
            e = [1] + [0] * (n - 1)
            c += 1
            bad += not (charpoly(Z, p) == g and len(minpoly(Z, p)) - 1 == n
                        and all(vmat(e, P, p) == ident(n)[j] for j, P in enumerate(powers(Z, n, p))))
    report("H13", "Section 9, Z = transpose of the companion matrix of g: char. poly. g, cyclic row vector e_1", c, bad)

# ------------------------------------------------------------ X. fields that are not prime: F_4, F_8, F_9
class Field:
    """The field with q = p^e elements.  An element is an integer 0..q-1; its digits in base p are the
    coefficients of a polynomial of degree below e, and products are reduced modulo an irreducible polynomial."""

    def __init__(self, p, e, modulus):
        self.q = q = p ** e
        digits = lambda a: [(a // p ** i) % p for i in range(e)]
        number = lambda c: sum(v * p ** i for i, v in enumerate(c))
        self.add = [[number([(x + y) % p for x, y in zip(digits(a), digits(b))]) for b in range(q)] for a in range(q)]
        self.neg = [number([(-x) % p for x in digits(a)]) for a in range(q)]
        self.mul = [[number(pdivmod(pmul(trim(digits(a)), trim(digits(b)), p), modulus, p)[1]) for b in range(q)]
                    for a in range(q)]
        self.inv = [0] + [self.mul[a].index(1) for a in range(1, q)]      # fails if the modulus is reducible


def xdot(u, v, F):
    acc = 0
    for a, b in zip(u, v):
        acc = F.add[acc][F.mul[a][b]]
    return acc


def xvmat(s, A, F):
    return [xdot(s, c, F) for c in zip(*A)]


def xmatv(A, x, F):
    return [xdot(r, x, F) for r in A]


def xpowers(Z, m, F):
    out, P = [], ident(len(Z))
    for _ in range(m):
        out.append(P)
        P = [[xdot(r, c, F) for c in zip(*Z)] for r in P]
    return out


def xrank(M, F):
    M = [list(r) for r in M]
    rk = 0
    for c in range(len(M[0]) if M else 0):
        i0 = next((i for i in range(rk, len(M)) if M[i][c]), None)
        if i0 is None:
            continue
        M[rk], M[i0] = M[i0], M[rk]
        inv = F.inv[M[rk][c]]
        M[rk] = [F.mul[inv][v] for v in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c]:
                f = F.neg[M[i][c]]
                M[i] = [F.add[a][F.mul[f][b]] for a, b in zip(M[i], M[rk])]
        rk += 1
        if rk == len(M):
            break
    return rk


def xlf_det(M, n, F):
    """Determinant of a square matrix of linear forms in s_1, ..., s_n over the field F."""
    if not M:
        return {(0,) * n: 1}
    out = {}
    for j, form in enumerate(M[0]):
        if not any(form):
            continue
        for mono, c in xlf_det([r[:j] + r[j + 1:] for r in M[1:]], n, F).items():
            if j % 2:
                c = F.neg[c]
            for i, f in enumerate(form):
                if f:
                    key = mono[:i] + (mono[i] + 1,) + mono[i + 1:]
                    out[key] = F.add[out.get(key, 0)][F.mul[c][f]]
    return {m: c for m, c in out.items() if c}


def xcompanion_T(g, F):
    n = len(g) - 1
    C = [[int(i == j + 1) if j < n - 1 else F.neg[g[i]] for j in range(n)] for i in range(n)]
    return [list(r) for r in zip(*C)]


def powers_of(a, d, F):                # 1, a, a^2, ..., a^d
    out = [1]
    for _ in range(d):
        out.append(F.mul[out[-1]][a])
    return out


def xrootless(d, F):
    """A random monic polynomial of degree d = 2 or 3 without a root in F: it is irreducible."""
    while True:
        g = [rng.randrange(F.q) for _ in range(d)] + [1]
        if all(xdot(g, powers_of(a, d, F), F) for a in range(F.q)):
            return g


def part_X():
    fields = [Field(2, 2, [1, 1, 1]), Field(2, 3, [1, 1, 0, 1]), Field(3, 2, [1, 0, 1])]
    c1 = b1 = c6 = b6 = c8 = b8 = c10 = b10 = c11 = b11 = c9 = b9 = c13 = b13 = c14 = b14 = c15 = b15 = 0
    for F in fields:
        q = F.q
        vectors = lambda n: [list(v) for v in itertools.product(range(q), repeat=n)]
        rand = lambda n: [[rng.randrange(q) for _ in range(n)] for _ in range(n)]
        singular = lambda M: xrank(M, F) < len(M)
        for n, reps in [(2, 8)] + ([(3, 5)] if q == 4 else []):            # Proposition 1 (i)
            for _ in range(reps):
                Zp = xpowers(rand(n), n + 1, F)
                for x in vectors(n):
                    kry = [xmatv(P, x, F) for P in Zp]
                    d = xrank(kry[:n], F)
                    for m in range(1, n + 2):
                        zero = sum(1 for s in vectors(n) if not any(xdot(s, w, F) for w in kry[:m]))
                        c1 += 1
                        b1 += zero != q ** (n - min(m, d))
        mats = ([[list(e[:2]), list(e[2:])] for e in itertools.product(range(q), repeat=4)] if q == 4 else
                [rand(2) for _ in range(300)])
        mats += [rand(3) for _ in range(120 if q == 4 else 40)] + [rand(4) for _ in range(12 if q == 4 else 3)]
        mats += [[[a * int(i == j) for j in range(n)] for i in range(n)] for a in range(q) for n in (2, 3)]
        mats += [xcompanion_T([rng.randrange(q) for _ in range(n)] + [1], F) for n in (3, 4) for _ in range(6)]
        for Z in mats:                                                      # Theorems 6 and 8
            n = len(Z)
            d = xrank([[v for r in P for v in r] for P in xpowers(Z, n, F)], F)
            for k in range(1, n + 1):
                Zp = xpowers(Z, k, F)
                forms = [[[P[i][col] for i in range(n)] for col in range(n)] for P in Zp]
                minors = [xlf_det([[forms[j][c] for c in J] for j in range(k)], n, F)
                          for J in itertools.combinations(range(n), k)]
                if d == n:
                    monos = sorted(set().union(*minors))
                    c6 += 1
                    b6 += xrank([[m.get(t, 0) for t in monos] for m in minors], F) != comb(n, k)
                elif k == d + 1:
                    c8 += 1
                    b8 += any(minors)
        for n, reps in [(2, 12)] + ([(3, 6)] if q == 4 else []):            # Theorem 7 and Theorem 7 (iii)
            for rep_ in range(reps):
                irreducible = rep_ % 2 == 0
                Z = xcompanion_T(xrootless(n, F), F) if irreducible else rand(n)
                Zp = xpowers(Z, n, F)
                rows = [[xvmat(s, P, F) for P in Zp] for s in vectors(n)]
                for k in range(1, n + 1):
                    w = 0
                    for cf in itertools.product(range(q), repeat=k):
                        if any(cf):
                            M = [[0] * n for _ in range(n)]
                            for j in range(k):
                                M = [[F.add[M[a][b]][F.mul[cf[j]][Zp[j][a][b]]] for b in range(n)] for a in range(n)]
                            w += q ** (n - xrank(M, F))
                    for W in subspaces(n, k, q):
                        bad_seeds = sum(1 for O in rows if singular([[xdot(O[j], v, F) for v in W] for j in range(k)]))
                        c10 += 1
                        b10 += (q - 1) * bad_seeds > q ** (n - k) * w
                        if irreducible:
                            c11 += 1
                            b11 += (q - 1) * bad_seeds > (q ** k - 1) * q ** (n - k)
        n = 2                                                               # Theorem 6 and Theorem 8 (ii)
        for r in (1, 2):
            for rep_ in range(8):
                irreducible = rep_ % 2 == 0
                while True:
                    Z, Z2 = [xcompanion_T(xrootless(n, F), F) if irreducible else rand(n) for _ in range(2)]
                    A = rand(n)
                    if xrank(A, F) >= r and all(xrank([[v for row in P for v in row] for P in xpowers(M, n, F)], F) == n
                                                for M in (Z, Z2)):
                        break
                left = [[xvmat(xvmat(s, P, F), A, F) for P in xpowers(Z, r, F)] for s in vectors(n)]
                right = [[xvmat(s, P, F) for P in xpowers(Z2, r, F)] for s in vectors(n)]
                some = 0
                for L in left:
                    for R in right:
                        M = [[xdot(u, v, F) for v in R] for u in L]
                        some += any(singular([row[:i] for row in M[:i]]) for i in range(1, r + 1))
                c9 += 1
                b9 += some * q > r * (r + 1) * q ** (2 * n)
                if irreducible:
                    c13 += 1
                    b13 += (q - 1) * some > 2 * r * q ** (2 * n)
        for r in (1, 2, 3) if q == 4 else (1, 2):                           # Proposition 9
            good = sum(1 for a in itertools.product(range(q), repeat=2 * r - 1)
                       if not any(singular([[a[u + v] for v in range(j)] for u in range(j)]) for j in range(1, r + 1)))
            c14 += 1
            b14 += good != (q - 1) ** r * q ** (r - 1)
        for n, reps in [(2, 6)] + ([(3, 3)] if q == 4 else []):            # Proposition 10
            for _ in range(reps):
                Zp = xpowers(rand(n), n, F)
                rows = [[xvmat(s, P, F) for P in Zp] for s in vectors(n)]
                for m in range(1, n + 1):
                    for k in range(1, n + 1):
                        for W in sample(subspaces(n, k, q), 8):
                            inj = sum(1 for O in rows if xrank([[xdot(O[j], v, F) for v in W] for j in range(m)], F) == k)
                            total = 0
                            for j in range(k + 1):
                                for U in subspaces(k, j, q):
                                    vecs = [xvmat(u, W, F) for u in U]
                                    D = xrank([xmatv(Zp[i], v, F) for v in vecs for i in range(m)], F) if j else 0
                                    total += (-1) ** j * q ** comb(j, 2) * q ** (n - D)
                            c15 += 1
                            b15 += inj != total
    report("X1", "F_4, F_8, F_9: Proposition 1 (i), zero output for q^(n - min(m, d_x)) seeds", c1, b1)
    report("X4", "F_4, F_8, F_9: Theorem 4, the minors are independent", c6, b6)
    report("X5", "F_4, F_8, F_9: Theorem 5 (ii), all minors of order deg(min. poly.) + 1 vanish", c8, b8)
    report("X6", "F_4, F_8, F_9: Theorem 6 with S the whole field", c9, b9)
    report("X7a", "F_4, F_8, F_9: Theorem 7 (i), every subspace", c10, b10)
    report("X7c", "F_4, F_8, F_9: Theorem 7 (iii), irreducible characteristic polynomial", c11, b11)
    report("X8", "F_4, F_8, F_9: Theorem 8 (ii), linear bound", c13, b13)
    report("X9", "F_4, F_8, F_9: Proposition 9, count of sequences", c14, b14)
    report("X10", "F_4, F_8, F_9: Proposition 10, exact injectivity", c15, b15)


# ------------------------------------------------------------ L. lowest terms (first proof of Theorem 4)
def part_L():
    """For Z the transpose of a companion matrix, the seed entries are the coefficients c_0, ..., c_(n-1) of h.
    Give c_i the weight i.  For a set I = {l_0 < ... < l_(k-1)} of columns the minor of O_k(Z, s) on I must have
    no monomial of weight below w(I) = sum(I) - k(k-1)/2; its diagonal monomial prod_j c_(l_j - j) must have
    coefficient 1; and among its monomials of weight w(I) that one must have the least sum of squared indices."""
    own = random.Random(31)                # a generator of its own: the other parts keep their cases
    cases = []
    for p, n in ((2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3), (3, 4), (5, 2), (5, 3), (7, 2), (7, 3)):
        gs = [list(low) + [1] for low in itertools.product(range(p), repeat=n)]      # every monic g of degree n
        if len(gs) > 130:
            gs = own.sample(gs, 130)
        cases += [(p, g) for g in gs]
    for p, n, count in ((2, 6), 6, 20), ((3, 5), 5, 25), ((5, 4), 4, 40), ((5, 5), 5, 12), ((11, 3), 3, 60), \
            ((13, 4), 4, 25), ((17, 3), 3, 40):
        cases += [(p[0], [own.randrange(p[0]) for _ in range(n)] + [1]) for _ in range(count)]
    c = bad = 0
    for p, g in cases:
        n = len(g) - 1
        Z = companion_T(g, p)
        for k in range(1, min(n, 4) + 1):
            F = sketch_forms(Z, k, p)
            for I in itertools.combinations(range(n), k):
                poly = lf_det([[F[j][col] for col in I] for j in range(k)], n, p)
                w = sum(I) - k * (k - 1) // 2
                diag = [0] * n
                for j, l in enumerate(I):
                    diag[l - j] += 1
                diag = tuple(diag)
                weight_of = lambda e: sum(i * a for i, a in enumerate(e))
                squares = lambda e: sum(i * i * a for i, a in enumerate(e))
                ok = (all(weight_of(e) >= w for e in poly) and poly.get(diag, 0) == 1
                      and all(squares(e) > squares(diag) for e in poly if weight_of(e) == w and e != diag))
                c += 1
                bad += not ok
    report("L4", "first proof of Theorem 4: lowest weight w(I), diagonal monomial with coefficient 1 and least Q", c, bad)


for part in (part_A, part_B, part_C, part_D, part_E, part_F, part_G, part_H, part_X, part_L):
    part()
if FAILURES:
    print("RESULT: MISMATCH in " + ", ".join(sorted(set(FAILURES))))
    sys.exit(1)
print("RESULT: every claim confirmed")
