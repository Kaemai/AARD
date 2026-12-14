#!/usr/bin/env python3
"""A fixed seed read through a sliding window: checks for Section 15 of Orbit_sketch_proof.pdf.

Plain Python 3, no packages, exact arithmetic only.  About five seconds.

    python3 orbit_sketch_sliding_windows.py

The Krylov matrix O_m(Z, s) has rows s, sZ, sZ^2, ...  The WINDOW AT SHIFT m consists of the k rows
sZ^m, ..., sZ^(m+k-1); it is the Krylov matrix O_k(Z, sZ^m) = O_k(Z, s) Z^m.  For a subspace W of dimension k
with basis matrix B, the window is injective on W exactly when

    D(m) = det( O_k(Z, s) Z^m B )

is not zero.  Here the seed is FIXED and the shift varies.  The file checks:

  1. COMPOUND RECURRENCE (Proposition 29 (i)).  D(m) = c(O_k) C^m c(B), with C the k-th compound matrix of Z, so
     D satisfies the recurrence of the characteristic polynomial of C, of order N = binomial(n, k).
  2. RUNS OF FAILING WINDOWS (Proposition 29 (ii)-(iv) and the remark on the longest run).
  3. FINITE FIELDS, PRIMITIVE CHARACTERISTIC POLYNOMIAL (Proposition 30 (i), (ii)).  Every subspace of each case:
     the failing shifts in one period are as many as the failing nonzero seeds, at most (q^k-1)(q^(n-k)-1)/(q-1).
  4. TRANSFER TO THE INTEGERS (Proposition 30 (iii)).  Integer Krylov sequences with failures planted at chosen
     shifts: the failures over Q lie among the failures modulo p, block by block.
  5. CHARACTERISTIC ZERO (Proposition 31).  Periodic failures in degenerate cases; for positive eigenvalues the
     complete set of failing shifts, computed with a proof that there are no others.
  6. THE SKOLEM PROBLEM INSIDE (Corollary 32 (c)).  For k = 1 the window determinants are an arbitrary integer
     linear recurrence sequence.

Corollary 32 (a), (b) rests on Hypothesis S, an effective solution of the Skolem problem.  That hypothesis is
not proved in the paper and nothing here tests it.

The enumerations never use the formulas they are compared with: windows are tested by computing ranks or
determinants directly.
"""
import itertools
import random
import sys
from fractions import Fraction
from math import comb, gcd, isqrt

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 2026
CHECKS = FAILED = 0


def check(condition, text):
    global CHECKS, FAILED
    CHECKS += 1
    if not condition:
        FAILED += 1
    print("   check: %s -- %s" % (text, "ok" if condition else "FAILED"))


# ---------------------------------------------------------------- exact linear algebra over the integers / rationals
def det_exact(M):
    """Determinant of a square matrix with integer or Fraction entries (fraction-free elimination)."""
    M = [[Fraction(x) for x in row] for row in M]
    n, d = len(M), Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            if M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return d


def matmul(A, B):
    return [[sum(a * b for a, b in zip(row, col)) for col in zip(*B)] for row in A]


def vecmat(v, A):
    return [sum(v[i] * A[i][j] for i in range(len(v))) for j in range(len(A[0]))]


def krylov_rows(Z, s, count):
    rows, v = [], list(s)
    for _ in range(count):
        rows.append(v)
        v = vecmat(v, Z)
    return rows


def window_dets(Z, s, B, k, T):
    """D(0), ..., D(T-1): the determinant of rows m, ..., m+k-1 of the Krylov sequence, times B."""
    rows = krylov_rows(Z, s, T + k)
    RB = [[sum(r[i] * B[i][j] for i in range(len(r))) for j in range(k)] for r in rows]
    return [det_exact(RB[m:m + k]) for m in range(T)]


def subsets(n, k):
    return list(itertools.combinations(range(n), k))


def minors(M, k, by_rows):
    """The maximal minors of a k x n matrix (by_rows) or of an n x k matrix, in the order of subsets(n, k)."""
    n = len(M[0]) if by_rows else len(M)
    if by_rows:
        return [det_exact([[M[i][j] for j in I] for i in range(k)]) for I in subsets(n, k)]
    return [det_exact([[M[i][j] for j in range(k)] for i in I]) for I in subsets(n, k)]


def compound(M, k):
    S = subsets(len(M), k)
    return [[det_exact([[M[i][j] for j in J] for i in I]) for J in S] for I in S]


def charpoly(M):
    """Coefficients c[0..n] of det(x I - M), with c[n] = 1 (Faddeev-LeVerrier)."""
    n = len(M)
    c = [Fraction(0)] * (n + 1)
    c[n] = Fraction(1)
    N = [[Fraction(0)] * n for _ in range(n)]
    for j in range(1, n + 1):
        N = matmul(M, N)
        for i in range(n):
            N[i][i] += c[n - j + 1]
        MN = matmul(M, N)
        c[n - j] = -sum(MN[i][i] for i in range(n)) / j
    return c


def kernel_basis(rows):
    """Integer vectors spanning the common kernel of the given integer rows."""
    n = len(rows[0])
    M = [[Fraction(x) for x in r] for r in rows]
    piv, rk = [], 0
    for c in range(n):
        pr = next((r for r in range(rk, len(M)) if M[r][c] != 0), None)
        if pr is None:
            continue
        M[rk], M[pr] = M[pr], M[rk]
        M[rk] = [x / M[rk][c] for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[rk])]
        piv.append(c)
        rk += 1
    basis = []
    for fc in (c for c in range(n) if c not in piv):
        v = [Fraction(0)] * n
        v[fc] = Fraction(1)
        for r, pc in enumerate(piv):
            v[pc] = -M[r][fc]
        den = 1
        for x in v:
            den = den * x.denominator // gcd(den, x.denominator)
        w = [int(x * den) for x in v]
        g = 0
        for x in w:
            g = gcd(g, abs(x))
        basis.append([x // g for x in w])
    return basis


def content(B, k):
    """The greatest common divisor of the k x k minors of the integer matrix B (1 for a basis of W meet Z^n)."""
    g = 0
    for x in minors(B, k, by_rows=False):
        g = gcd(g, abs(int(x)))
    return g


# ------------------------------------------------------------------ prime fields
def rank_mod(M, p):
    M = [[x % p for x in row] for row in M]
    rk = 0
    for c in range(len(M[0]) if M else 0):
        piv = next((r for r in range(rk, len(M)) if M[r][c]), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][c], -1, p)
        M[rk] = [x * inv % p for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c]:
                f = M[r][c]
                M[r] = [(x - f * y) % p for x, y in zip(M[r], M[rk])]
        rk += 1
    return rk


def polmulmod(a, b, g, p):
    n = len(g) - 1
    res = [0] * (2 * n)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] = (res[i + j] + x * y) % p
    for d in range(2 * n - 1, n - 1, -1):
        c = res[d]
        if c:
            for i in range(n + 1):
                res[d - n + i] = (res[d - n + i] - c * g[i]) % p
    return res[:n]


def is_primitive(g, p):
    """g monic of degree n over F_p (coefficients g[0..n]): irreducible, and t has order p^n - 1 modulo g.
    Decided by brute force: the powers t, t^2, ... are all different from 1 until the exponent p^n - 1, which
    forces F_p[t]/(g) to have a cyclic group of p^n - 1 units, that is, to be a field generated by t."""
    n = len(g) - 1
    if g[0] % p == 0:
        return False
    one = [1] + [0] * (n - 1)
    t = ([0, 1] + [0] * (n - 2)) if n > 1 else [(-g[0]) % p]
    x = t[:]
    for e in range(1, p ** n - 1):
        if x == one:
            return False
        x = polmulmod(x, t, [c % p for c in g], p)
    return x == one


def polpowmod(a, e, g, p):
    n = len(g) - 1
    result = [1] + [0] * (n - 1)
    while e:
        if e & 1:
            result = polmulmod(result, a, g, p)
        a = polmulmod(a, a, g, p)
        e >>= 1
    return result


def prime_factors(m):
    out, d = [], 2
    while d * d <= m:
        if m % d == 0:
            out.append(d)
            while m % d == 0:
                m //= d
        d += 1
    return out + ([m] if m > 1 else [])


def is_primitive_fast(g, p):
    """The same property as is_primitive, by exponentiation: t is a unit of order exactly p^n - 1 modulo g.
    An element of that order exists only when the ring has p^n - 1 units, that is, when g is irreducible."""
    n = len(g) - 1
    g = [c % p for c in g]
    if g[0] == 0 or n < 2:
        return False
    t = [0, 1] + [0] * (n - 2)
    one = [1] + [0] * (n - 1)
    order = p ** n - 1
    if polpowmod(t, order, g, p) != one:
        return False
    return all(polpowmod(t, order // r, g, p) != one for r in prime_factors(order))


def kernel_mod(M, p):
    """A basis of the vectors x with M x = 0 modulo p."""
    M = [[x % p for x in row] for row in M]
    n, piv, rk = len(M[0]), [], 0
    for c in range(n):
        pr = next((r for r in range(rk, len(M)) if M[r][c]), None)
        if pr is None:
            continue
        M[rk], M[pr] = M[pr], M[rk]
        inv = pow(M[rk][c], -1, p)
        M[rk] = [x * inv % p for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c]:
                f = M[r][c]
                M[r] = [(x - f * y) % p for x, y in zip(M[r], M[rk])]
        piv.append(c)
        rk += 1
    basis = []
    for fc in (c for c in range(n) if c not in piv):
        v = [0] * n
        v[fc] = 1
        for r, pc in enumerate(piv):
            v[pc] = (-M[r][fc]) % p
        basis.append(v)
    return basis


def pluecker_relation(x):
    """For n = 4, k = 2: the one quadratic relation among the six coordinates x_01, x_02, x_03, x_12, x_13, x_23
    of a plane.  A nonzero vector is the coordinate vector of a plane exactly when this vanishes."""
    return x[0] * x[5] - x[1] * x[4] + x[2] * x[3]


def companion(g):
    """Z with s Z = (coefficients of t times the polynomial with coefficient vector s) modulo g: the transpose of
    the companion matrix of g.  Its characteristic polynomial is g."""
    n = len(g) - 1
    Z = [[0] * n for _ in range(n)]
    for i in range(n - 1):
        Z[i][i + 1] = 1
    for j in range(n):
        Z[n - 1][j] = -g[j]
    return Z


def all_subspaces(n, k, p):
    """Every k-dimensional subspace of F_p^n once, as an n x k basis matrix (reduced echelon form)."""
    for pivots in subsets(n, k):
        free = [(r, c) for r in range(k) for c in range(pivots[r] + 1, n) if c not in pivots]
        for vals in itertools.product(range(p), repeat=len(free)):
            rows = [[0] * n for _ in range(k)]
            for r in range(k):
                rows[r][pivots[r]] = 1
            for (r, c), v in zip(free, vals):
                rows[r][c] = v
            yield [[rows[r][i] for r in range(k)] for i in range(n)]


def gaussian_binomial(n, k, q):
    """The number of subspaces of dimension k of F_q^n."""
    num = den = 1
    for i in range(k):
        num *= q ** (n - i) - 1
        den *= q ** (i + 1) - 1
    return num // den


def window_fails_mod(rows, B, k, p):
    RB = [[sum(r[i] * B[i][j] for i in range(len(r))) % p for j in range(k)] for r in rows]
    return rank_mod(RB, p) < k


def longest_cyclic_run(flags):
    if all(flags):
        return len(flags)
    best = cur = 0
    for f in flags + flags:
        cur = cur + 1 if f else 0
        best = max(best, cur)
    return best


# ====================================================================================================== part 1
def part_1():
    print("1. COMPOUND RECURRENCE  (Proposition 29 (i))")
    rnd = random.Random(SEED)
    ok_formula = ok_rec = ok_int = ok_hankel = True
    cases = 0
    for n, k in ((3, 1), (3, 2), (4, 1), (4, 2), (4, 3), (5, 2), (5, 3), (6, 2)):
        N = comb(n, k)
        for _ in range(2):
            Z = [[rnd.randint(-3, 3) for _ in range(n)] for _ in range(n)]
            s = [rnd.randint(-3, 3) for _ in range(n)]
            B = [[rnd.randint(-3, 3) for _ in range(k)] for _ in range(n)]
            T = 2 * N + 3
            D = window_dets(Z, s, B, k, T)
            # D(m) = c(O_k) C^m c(B), C the k-th compound matrix of Z
            cO = minors(krylov_rows(Z, s, k), k, by_rows=True)
            cB = minors(B, k, by_rows=False)
            C = compound(Z, k)
            v = cO[:]
            for m in range(min(T, N + 2)):
                ok_formula &= sum(a * b for a, b in zip(v, cB)) == D[m]
                v = vecmat(v, C)
            # the recurrence of the characteristic polynomial of the compound matrix
            c = charpoly(C)
            ok_int &= all(x.denominator == 1 for x in c)
            ok_rec &= all(sum(c[i] * D[m + i] for i in range(N + 1)) == 0 for m in range(T - N))
            # W spanned by x, Zx, ..., Z^(k-1) x: D(m) is the Hankel determinant of the outputs a_i = s Z^i x
            x = [rnd.randint(-3, 3) for _ in range(n)]
            cols, y = [], x[:]
            for _ in range(k):
                cols.append(y)
                y = [sum(Z[i][j] * y[j] for j in range(n)) for i in range(n)]
            BK = [[cols[c2][i] for c2 in range(k)] for i in range(n)]
            rows = krylov_rows(Z, s, 12 + 2 * k)
            a_seq = [sum(r[i] * x[i] for i in range(n)) for r in rows]
            DK = window_dets(Z, s, BK, k, 12)
            ok_hankel &= all(DK[m] == det_exact([[a_seq[m + i + j] for j in range(k)] for i in range(k)])
                             for m in range(12))
            cases += 1
    print("   %d random integer cases, n = 3..6: D(m) compared with the compound form, and the recurrence of" % cases)
    print("   order N = binomial(n, k) tested on 2N + 3 terms")
    check(ok_formula, "D(m) = c(O_k(Z,s)) C^m c(B) for the k-th compound matrix C of Z")
    check(ok_rec, "D satisfies the recurrence of the characteristic polynomial of C, of order binomial(n, k)")
    check(ok_int, "for an integer matrix Z that polynomial has integer coefficients")
    check(ok_hankel, "W spanned by x, Zx, ..., Z^(k-1)x: D(m) is the Hankel determinant det(a(m+i+j)), a(i) = sZ^ix")
    print()


# ====================================================================================================== part 2
def initial_run_mod(rows, B, k, p, limit):
    """The number of consecutive failing windows starting at shift 0, up to the given limit."""
    run = 0
    while run < limit and window_fails_mod(rows[run:run + k], B, k, p):
        run += 1
    return run


def part_2():
    print("2. RUNS OF FAILING WINDOWS  (Proposition 29 (ii)-(iv) and the remark on the longest run)")
    rnd = random.Random(SEED + 1)
    # (a) D(m) = sum_I sigma_I V_I p_I lambda_I^m for a diagonal Z (coordinates in an eigenbasis)
    ok = True
    for lam, k in (((2, 3, 5, 7), 2), ((2, 3, 5, 7), 3), ((1, 2, 4, 8, 16), 2), ((2, -3, 5), 1),
                   ((2, -3, 5, 7, 11), 3)):
        n = len(lam)
        sigma = [rnd.randint(1, 4) * rnd.choice((1, -1)) for _ in range(n)]
        Bp = [[rnd.randint(-3, 3) for _ in range(k)] for _ in range(n)]
        Z = [[lam[i] if i == j else 0 for j in range(n)] for i in range(n)]
        D = window_dets(Z, sigma, Bp, k, 12)
        p = minors(Bp, k, by_rows=False)
        for m in range(12):
            total = Fraction(0)
            for I, pI in zip(subsets(n, k), p):
                sig = 1
                for i in I:
                    sig *= sigma[i]
                V = 1
                for a in range(k):
                    for b in range(a + 1, k):
                        V *= lam[I[b]] - lam[I[a]]
                lamI = 1
                for i in I:
                    lamI *= lam[i]
                total += sig * V * pI * lamI ** m
            ok &= total == D[m]
    check(ok, "D(m) = sum over the k-subsets I of sigma_I V_I p_I lambda_I^m, for diagonal Z")

    # (b) distinct products and a cyclic seed: the Pluecker vectors of N consecutive windows are independent
    lam = (2, 3, 5, 7, 11)
    n = len(lam)
    Z = [[lam[i] if i == j else 0 for j in range(n)] for i in range(n)]
    s = [1] * n
    ok_indep = ok_run = ok_long = True
    for k in (1, 2, 3, 4):
        N = comb(n, k)
        rows = krylov_rows(Z, s, 3 * N + n)
        for start in (0, 1, 7):
            P = [minors(rows[m:m + k], k, by_rows=True) for m in range(start, start + N)]
            ok_indep &= det_exact(P) != 0
        # W = common kernel of rows k-1, ..., n-2: each window 0, ..., n-2 contains a row that vanishes on W
        ker = kernel_basis(rows[k - 1:n - 1])
        B = [[ker[c][i] for c in range(k)] for i in range(n)]
        D = window_dets(Z, s, B, k, 3 * N)
        ok_run &= len(ker) == k and all(D[m] == 0 for m in range(n - 1)) and D[n - 1] != 0
        for trial in range(4):
            if trial:
                B = [[rnd.randint(-2, 2) for _ in range(k)] for _ in range(n)]
                D = window_dets(Z, s, B, k, 3 * N)
                if all(x == 0 for x in minors(B, k, by_rows=False)):
                    continue
            run = cur = 0
            for x in D:
                cur = cur + 1 if x == 0 else 0
                run = max(run, cur)
            ok_long &= run < N
    ok_indep_p = True
    for (p, n2), g in sorted(PRIMITIVE.items()):
        Zp = [[x % p for x in row] for row in companion(g)]
        rows, v = [], [1] + [0] * (n2 - 1)
        for _ in range(comb(n2, n2 // 2) + n2 + 1):
            rows.append(v)
            v = [x % p for x in vecmat(v, Zp)]
        for k in range(1, n2):
            N = comb(n2, k)
            P = [[int(x) % p for x in minors(rows[m:m + k], k, by_rows=True)] for m in range(N)]
            ok_indep_p &= rank_mod(P, p) == N
    check(ok_indep, "diag(2,3,5,7,11), seed (1,...,1): the Pluecker vectors of N consecutive windows are independent")
    check(ok_indep_p, "the same over F_p for the nine primitive moduli of part 3 and every k")
    check(ok_long, "so no subspace fails N consecutive windows (tried: the subspace of the next check, random ones)")
    check(ok_run, "the common kernel of rows k-1, ..., n-2 fails the n - 1 windows 0, ..., n-2 and not window n-1")

    # (c) the hypothesis is needed: Z = diag(1, -1, 2, -2), cyclic seed, and a plane on which EVERY window fails
    Z = [[1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 2, 0], [0, 0, 0, -2]]
    s = [1, 1, 1, 1]
    B = [[1, 0], [1, 0], [0, 1], [0, 1]]
    D = window_dets(Z, s, B, 2, 40)
    cyclic = det_exact(krylov_rows(Z, s, 4)) != 0
    prods = sorted(Z[i][i] * Z[j][j] for i, j in subsets(4, 2))
    check(cyclic and all(x == 0 for x in D) and len(set(prods)) < 6,
          "diag(1,-1,2,-2), cyclic seed (1,1,1,1), equal products: every window fails on one plane")

    # (d) the longest run for n = 4, k = 2 (N = 6): between n - 1 = 3 and N - 1 = 5
    print("   The longest run for n = 4, k = 2.  A run of 5 exists exactly when the one vector orthogonal to the")
    print("   Pluecker vectors of windows 0..4 is the coordinate vector of a plane.")
    ok_crit = ok_seed = ok_range = True
    counts, hist = {}, {}
    for p in (2, 3, 5, 7):
        total = with5 = 0
        for coeffs in itertools.product(range(p), repeat=4):
            g = list(coeffs) + [1]
            if not is_primitive_fast(g, p):
                continue
            total += 1
            Zp = [[x % p for x in row] for row in companion(g)]
            seeds = [[1, 0, 0, 0]]
            if p <= 3:
                seeds.append([rnd.randrange(p) for _ in range(3)] + [1])
            found, longs = [], []
            for sd in seeds:
                rows, v = [], sd[:]
                for _ in range(8):
                    rows.append(v)
                    v = [x % p for x in vecmat(v, Zp)]
                P = [[int(x) % p for x in minors(rows[m:m + 2], 2, by_rows=True)] for m in range(5)]
                ker = kernel_mod(P, p)
                crit = len(ker) == 1 and pluecker_relation(ker[0]) % p == 0
                ok_crit &= len(ker) == 1
                if p <= 3:                                   # compare with a search over every plane
                    longest = max(initial_run_mod(rows, B2, 2, p, 6) for B2 in all_subspaces(4, 2, p))
                    ok_crit &= (longest == 5) == crit
                    ok_range &= 3 <= longest <= 5
                    hist[(p, longest)] = hist.get((p, longest), 0) + 1
                    longs.append(longest)
                found.append(crit)
            ok_seed &= len(set(found)) == 1 and len(set(longs)) <= 1
            with5 += found[0]
        counts[p] = (with5, total)
        print("     F_%d: %3d primitive quartics, a run of 5 for %3d of them" % (p, total, with5))
    for p in (2, 3):
        print("     F_%d, by a search over every plane (two seeds each): longest run %s"
              % (p, ", ".join("%d in %d searches" % (r, hist[(p, r)]) for r in (3, 4, 5) if (p, r) in hist)))
    check(ok_crit, "over F_2 and F_3 a search over every plane finds a run of 5 exactly when the criterion holds")
    check(ok_seed and ok_range, "there the longest run is 3, 4 or 5 and is the same for two different seeds")
    check(counts == {2: (2, 2), 3: (4, 8), 5: (16, 48), 7: (40, 160)},
          "a run of 5 for 2 of 2, 4 of 8, 16 of 48, 40 of 160 primitive quartics over F_2, F_3, F_5, F_7")

    ok_q = True
    for lam in ((2, 3, 5, 7), (1, 2, 3, 4), (1, 2, 4, 8), (2, 3, 5, 11), (1, -2, 3, 5), (1, 3, 9, 27)):
        Z = [[lam[i] if i == j else 0 for j in range(4)] for i in range(4)]
        s = [1, 1, 1, 1]
        rows = krylov_rows(Z, s, 32)
        P = [[int(x) for x in minors(rows[m:m + 2], 2, by_rows=True)] for m in range(26)]
        # no plane fails five consecutive windows, at any of the first twenty starting shifts
        for start in range(20):
            ker = kernel_basis(P[start:start + 5])
            ok_q &= len(ker) == 1 and pluecker_relation(ker[0]) != 0
        # a plane that fails windows 0, 1, 2, 3: a point of the line orthogonal to four Pluecker vectors that
        # satisfies the quadratic relation
        x1, x2 = kernel_basis(P[:4])
        A, C = pluecker_relation(x1), pluecker_relation(x2)
        Bq = pluecker_relation([u + v for u, v in zip(x1, x2)]) - A - C
        disc = Bq * Bq - 4 * A * C
        root = isqrt(disc) if disc >= 0 else -1
        ok_q &= root >= 0 and root * root == disc and A != 0
        a, b = -Bq + root, 2 * A
        x = [a * u + b * v for u, v in zip(x1, x2)]
        ok_q &= pluecker_relation(x) == 0 and any(x)
        X = [[0] * 4 for _ in range(4)]                      # the skew matrix of x; its columns span the plane
        for (i, j), val in zip(subsets(4, 2), x):
            X[i][j], X[j][i] = val, -val
        cols = [[X[i][j] for i in range(4)] for j in range(4)]
        pair = next((c1, c2) for c1 in cols for c2 in cols
                    if any(c1[i] * c2[j] - c1[j] * c2[i] for i in range(4) for j in range(4)))
        Bw = [[pair[0][i], pair[1][i]] for i in range(4)]
        D = window_dets(Z, s, Bw, 2, 12)
        ok_q &= all(D[m] == 0 for m in range(4)) and all(D[m] != 0 for m in range(4, 12))
    check(ok_q, "six diagonal Z over Q: a rational plane fails windows 0-3 only; no plane fails five in a row")
    print()


# ====================================================================================================== part 3
PRIMITIVE = {(2, 3): [1, 1, 0, 1], (2, 4): [1, 1, 0, 0, 1], (2, 5): [1, 0, 1, 0, 0, 1],
             (2, 6): [1, 0, 0, 0, 0, 1, 1], (3, 3): [1, 2, 0, 1], (3, 4): [2, 1, 0, 0, 1], (5, 3): [2, 3, 0, 1],
             (7, 2): [3, 1, 1], (7, 3): [2, 1, 1, 1]}
NOT_ATTAINED = ((2, 5, 2), (2, 5, 3), (2, 6, 2), (2, 6, 4))


def part_3():
    print("3. FINITE FIELDS, PRIMITIVE CHARACTERISTIC POLYNOMIAL  (Proposition 30 (i), (ii); Theorem 23)")
    print("   Every subspace of every dimension, every shift of one period, every nonzero seed.")
    print("     p   n   k   subspaces   period   most failing shifts   bound   longest run   n-1   N-1")
    ok_prim = ok_period = ok_equal = ok_bound = ok_attained = ok_runs = ok_count = True
    total_w, shorter = 0, []
    for (p, n), g in sorted(PRIMITIVE.items()):
        ok_prim &= is_primitive(g, p)
        Z = [[x % p for x in row] for row in companion(g)]
        period = p ** n - 1
        s = [1] + [0] * (n - 1)
        rows, v = [], s[:]
        for _ in range(period + n):
            rows.append(v)
            v = [x % p for x in vecmat(v, Z)]
        ok_period &= rows[period] == rows[0] and all(rows[m] != rows[0] for m in range(1, period))
        seeds = [list(x) for x in itertools.product(range(p), repeat=n) if any(x)]
        seed_windows = {}
        for sd in seeds:
            w, x = [], sd[:]
            for _ in range(n):
                w.append(x)
                x = [y % p for y in vecmat(x, Z)]
            seed_windows[tuple(sd)] = w
        for k in range(1, n):
            N = comb(n, k)
            bound = (p ** k - 1) * (p ** (n - k) - 1) // (p - 1)
            most = longest = count_w = 0
            for B in all_subspaces(n, k, p):
                count_w += 1
                bad = [window_fails_mod(rows[m:m + k], B, k, p) for m in range(period)]
                failing_seeds = sum(window_fails_mod(seed_windows[tuple(sd)][:k], B, k, p) for sd in seeds)
                ok_equal &= sum(bad) == failing_seeds
                ok_bound &= sum(bad) <= bound
                most = max(most, sum(bad))
                longest = max(longest, longest_cyclic_run(bad))
            ok_count &= count_w == gaussian_binomial(n, k, p)
            ok_attained &= (most == bound) != ((p, n, k) in NOT_ATTAINED)
            ok_runs &= n - 1 <= longest <= N - 1
            if longest < N - 1:
                shorter.append("(p, n, k) = (%d, %d, %d): %d against %d" % (p, n, k, longest, N - 1))
            total_w += count_w
            print("    %2d  %2d  %2d   %6d    %6d        %6d           %6d      %4d        %3d   %3d"
                  % (p, n, k, count_w, period, most, bound, longest, n - 1, N - 1))
    check(ok_prim, "the nine moduli are primitive (the powers of t run through all nonzero residues)")
    check(ok_period, "the seeds s Z^m, 0 <= m < q^n - 1, are distinct and return to s: every nonzero seed once")
    check(ok_count and total_w == 3694,
          "every subspace is enumerated: the counts are the Gaussian binomial coefficients")
    check(ok_equal, "for each of the %d subspaces: failing shifts in a period = failing nonzero seeds" % total_w)
    check(ok_bound, "they number at most (q^k - 1)(q^(n-k) - 1)/(q - 1), the bound of Theorem 23")
    check(ok_attained, "the bound is attained except for (p, n, k) = (2,5,2), (2,5,3), (2,6,2), (2,6,4)")
    check(ok_runs, "the longest run of failing windows lies between n - 1 and binomial(n, k) - 1 in every case")
    check(shorter == ["(p, n, k) = (2, 6, 3): 17 against 19"],
          "observed: the longest run is N - 1 in every case above except (p, n, k) = (2, 6, 3), where it is 17")
    print()


# ====================================================================================================== part 4
def planted_subspace(rows, k, n, shifts, rnd):
    """A basis matrix B of a k-dimensional subspace on which the windows at the given k shifts fail: column c lies in
    the kernel of the window at shifts[c]."""
    for _ in range(50):
        cols = []
        for a in shifts:
            ker = kernel_basis(rows[a:a + k])
            coef = [rnd.randint(-2, 2) for _ in ker]
            w = [sum(c * b[i] for c, b in zip(coef, ker)) for i in range(n)]
            if not any(w):
                w = ker[0]
            cols.append(w)
        B = [[cols[c][i] for c in range(k)] for i in range(n)]
        if content(B, k):
            return B
    raise RuntimeError("no independent planted vectors")


def poly_text(g):
    n, out = len(g) - 1, ""
    for i in range(n, -1, -1):
        c = g[i]
        if c == 0:
            continue
        mono = "" if i == 0 else ("t" if i == 1 else "t^%d" % i)
        mag = "" if (abs(c) == 1 and i) else str(abs(c))
        out += (" - " if c < 0 else (" + " if out else "")) + mag + mono
    return out.strip()


def part_4():
    print("4. TRANSFER TO THE INTEGERS  (Proposition 30 (iii))")
    rnd = random.Random(SEED + 3)
    # integer polynomials that are primitive modulo several primes at once
    cases = (([1, -1, 0, 1], (2, 3)), ([-3, -1, 0, 1], (2, 5)), ([-2, -1, 0, 1], (3, 5)),
             ([-1, 1, 0, 0, 1], (2, 3)), ([3, 2, 1], (5, 7)))
    ok_prim = ok_sub = ok_block = ok_planted = ok_periodic = True
    print("   Z = companion matrix of g, seed (1, 0, ..., 0), failures planted at k chosen shifts.")
    table = []
    for g, primes in cases:
        n = len(g) - 1
        ok_prim &= all(is_primitive([c % p for c in g], p) for p in primes)
        Z = companion(g)
        s = [1] + [0] * (n - 1)
        T = 2 * max(p ** n - 1 for p in primes)
        rows = krylov_rows(Z, s, T + n)
        for k in range(1, n):
            shifts = sorted(rnd.sample(range(3, 40), k))
            B = planted_subspace(rows, k, n, shifts, rnd)
            c = content(B, k)
            D = [int(d) // c for d in window_dets(Z, s, B, k, T)]      # the determinants for a basis of W meet Z^n
            E = [m for m in range(T) if D[m] == 0]
            ok_planted &= set(shifts) <= set(E)
            for p in primes:
                period = p ** n - 1
                Ep = [m for m in range(T) if D[m] % p == 0]
                bound = (p ** k - 1) * (p ** (n - k) - 1) // (p - 1)
                blocks = [sum(1 for m in Ep if a <= m < a + period) for a in range(T - period + 1)]
                ok_sub &= set(E) <= set(Ep)
                ok_block &= max(blocks) <= bound
                ok_periodic &= all((D[m] % p == 0) == (D[m + period] % p == 0) for m in range(T - period))
                table.append((poly_text(g), k, shifts, T, E, p, max(blocks), period, bound))
    print("     g                 k   planted      failing over Q (shifts below T)    T      p   most per block"
          "   bound")
    for g, k, shifts, T, E, p, most, period, bound in table:
        print("     %-16s  %d   %-11s  %-33s  %-5d  %d   %3d of %-5d     %3d"
              % (g, k, ",".join(map(str, shifts)), ",".join(map(str, E)), T, p, most, period, bound))
    check(ok_prim, "each g is primitive modulo each of its primes")
    check(ok_planted, "the planted shifts fail over Q")
    check(ok_sub, "every shift that fails over Q fails modulo p")
    check(ok_periodic, "modulo p the failures are periodic with period p^n - 1")
    check(ok_block, "every block of p^n - 1 consecutive shifts has at most (p^k-1)(p^(n-k)-1)/(p-1) failures")
    print()


# ====================================================================================================== part 5
def part_5():
    print("5. CHARACTERISTIC ZERO  (Proposition 31)")
    rnd = random.Random(SEED + 4)
    # (a) degenerate: the f-circulant shift, Z^n = f
    n, f, k = 5, 3, 2
    g = [-f] + [0] * (n - 1) + [1]
    Z = companion(g)
    s = [rnd.randint(-3, 3) for _ in range(n)]
    rows = krylov_rows(Z, s, 6 * n)
    B = planted_subspace(rows, k, n, [1, 3], rnd)
    D = window_dets(Z, s, B, k, 5 * n)
    check(all(D[m + n] == f ** k * D[m] for m in range(4 * n)) and D[1] == 0 and D[1 + n] == 0 and D[3 + 2 * n] == 0,
          "modulus t^n - f: D(m + n) = f^k D(m), so the failing shifts are whole residue classes modulo n")
    # (b) a progression of failures with a cyclic seed: Z = diag(1, -1, 2), w = (1, 1, 0)
    Z = [[1, 0, 0], [0, -1, 0], [0, 0, 2]]
    D = window_dets(Z, [1, 1, 1], [[1], [1], [0]], 1, 40)
    check(all((D[m] == 0) == (m % 2 == 1) for m in range(40)),
          "diag(1, -1, 2), seed (1,1,1), W spanned by (1,1,0): the failing shifts are exactly the odd numbers")

    # (c) positive eigenvalues: the complete set of failing shifts, with proof
    lam = (2, 3, 5, 7)
    n = 4
    P = [[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [0, 0, 0, 1]]              # unimodular
    Pinv = [[1, -1, 1, -1], [0, 1, -1, 1], [0, 0, 1, -1], [0, 0, 0, 1]]
    assert matmul(P, Pinv) == [[int(i == j) for j in range(n)] for i in range(n)]
    Z = matmul(matmul(Pinv, [[lam[i] if i == j else 0 for j in range(n)] for i in range(n)]), P)
    s = vecmat([1, 1, 1, 1], P)                                                # sigma = s P^-1 = (1, 1, 1, 1)
    rows = krylov_rows(Z, s, 60)

    def all_failing_shifts(B, k):
        """Every failing shift of W = column space of B, and the data of the proof that there are no others:
        D(m) = sum of c_I lambda_I^m exactly, and from T0 on the largest term exceeds the sum of the others."""
        p = minors(matmul(P, B), k, by_rows=False)
        coeff = {}
        for I, pI in zip(subsets(n, k), p):
            V = 1
            for a in range(k):
                for b in range(a + 1, k):
                    V *= lam[I[b]] - lam[I[a]]
            lamI = 1
            for i in I:
                lamI *= lam[i]
            coeff[lamI] = coeff.get(lamI, 0) + V * pI                         # sigma_I = 1
        terms = sorted((l, c) for l, c in coeff.items() if c != 0)
        top_l, top_c = terms[-1]
        T0 = 0                                              # the ratio of the two sides decreases with the shift
        while abs(top_c) * top_l ** T0 <= sum(abs(c) * l ** T0 for l, c in terms[:-1]):
            T0 += 1
        D = window_dets(Z, s, B, k, T0 + 5)
        exact = all(D[m] == sum(c * l ** m for l, c in terms) for m in range(T0 + 5))
        return [m for m in range(T0) if D[m] == 0], T0, len(terms), exact

    ok_all = True
    print("   Z = P^-1 diag(2, 3, 5, 7) P with integer entries, cyclic seed; failures planted at chosen shifts.")
    for k in (1, 2, 3):
        shifts = sorted(rnd.sample(range(2, 30), k))
        B = planted_subspace(rows, k, n, shifts, rnd)
        E, T0, nterms, exact = all_failing_shifts(B, k)
        ok_all &= exact and set(shifts) <= set(E) and len(E) <= nterms - 1
        print("     k = %d: planted %-14s all failing shifts: %-14s (none from %d on; %d terms: at most %d zeros)"
              % (k, shifts, E, T0, nterms, nterms - 1))
    check(ok_all, "positive eigenvalues: the failing shifts are found completely, at most (number of terms) - 1")
    # k = 1 and k = n - 1: any n - 1 shifts can be made to fail, and then no other shift fails
    shifts = sorted(rnd.sample(range(2, 30), n - 1))
    w = kernel_basis([rows[a] for a in shifts])
    E1, T0, nterms, exact1 = all_failing_shifts([[x] for x in w[0]], 1)
    shifts3 = sorted(rnd.sample(range(2, 30), n - 1))
    B3 = planted_subspace(rows, n - 1, n, shifts3, rnd)
    E3, T0, nterms, exact3 = all_failing_shifts(B3, n - 1)
    print("     k = 1: the line orthogonal to rows %s fails at exactly %s" % (shifts, E1))
    print("     k = 3: planted %s, fails at exactly %s" % (shifts3, E3))
    check(len(w) == 1 and exact1 and E1 == shifts and exact3 and E3 == shifts3,
          "k = 1 and k = n - 1: n - 1 prescribed shifts fail and no others; the bound N - 1 is attained")
    print()


# ====================================================================================================== part 6
def part_6():
    print("6. THE SKOLEM PROBLEM INSIDE  (Corollary 32 (c))")
    rnd = random.Random(SEED + 5)
    ok = True
    for _ in range(20):
        n = rnd.randint(2, 6)
        a = [rnd.randint(-3, 3) for _ in range(n)]                  # u(m+n) = a[n-1] u(m+n-1) + ... + a[0] u(m)
        u = [rnd.randint(-3, 3) for _ in range(n)]
        for m in range(40):
            u.append(sum(a[i] * u[m + i] for i in range(n)))
        # state x_m = (u_m, ..., u_(m+n-1))^T, x_(m+1) = C x_m, u_m = e_1 C^m x_0
        C = [[int(j == i + 1) for j in range(n)] for i in range(n - 1)] + [a[:]]
        D = window_dets(C, [1] + [0] * (n - 1), [[u[i]] for i in range(n)], 1, 40)
        ok &= all(D[m] == u[m] for m in range(40))
    check(ok, "k = 1, companion matrix, seed e_1, W spanned by the initial values: D(m) is the m-th term")
    u = [0, 0, 1]
    for m in range(3, 6000):
        u.append(2 * u[-1] - 4 * u[-2] + 4 * u[-3])
    zeros = [m for m, x in enumerate(u) if x == 0]
    check(zeros == [0, 1, 4, 6, 13, 52],
          "u(m+3) = 2u(m+2) - 4u(m+1) + 4u(m), u = 0, 0, 1, ...: zeros below 6000 exactly at 0, 1, 4, 6, 13, 52")
    print("   Whether a sequence like the last one has a zero beyond the range searched is the Skolem problem.")
    print("   Corollary 32 (a), (b) assumes that it can be decided (Hypothesis S); that is not tested here.")
    print()


for part in (part_1, part_2, part_3, part_4, part_5, part_6):
    part()
print("%d checks" % CHECKS)
if FAILED:
    print("RESULT: %d checks FAILED" % FAILED)
    sys.exit(1)
print("RESULT: every check of the sliding-window section passed")
