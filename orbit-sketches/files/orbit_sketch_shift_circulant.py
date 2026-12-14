#!/usr/bin/env python3
"""
orbit_sketch_shift_circulant.py -- checks of the results added in version 5 of Orbit_sketch_proof.pdf.

Plain Python 3, no packages.  The Krylov matrix O_k(Z, s), here called the orbit sketch, has rows
s, sZ, ..., sZ^(k-1).  For Z the transpose of the companion matrix of a monic g, row j holds the
coefficients of t^j h mod g, where h is the polynomial with coefficient vector s.  For g = t^n the full
matrix O_n(Z, s) is the upper triangular Toeplitz matrix with first row s ("the shift"), and for
g = t^n - 1 it is a circulant matrix.  A seed is nonsingular when O_n(Z, s) is nonsingular.

  1. FEW SMALL FACTORS: THE CIRCULANT  (Corollary 18)
  2. NONSINGULAR SEEDS: A BOUND THAT DOES NOT GROW WITH THE NUMBER OF ROWS  (Theorem 19)
  3. THE SHIFT: WORST CASES OVER EVERY SUBSPACE  (Theorem 19 (iii), Proposition 21)
  4. TWO SIDES  (Theorem 20, Proposition 21)
  5. RECOVERY FROM TWO SKETCHES: MORE ROWS, AND A CHECK  (Corollary 15, items (iv) to (vi))
  6. HASHING WITH A SHIFT REGISTER  (Remark 9)
  7. A DETERMINISTIC FAMILY  (Corollary 17)
  8. A LARGER INSTANCE  (n = 2048)

Small cases are enumerated in full: every subspace, every seed or every pair of seeds.  Larger cases
are sampled, and a sampled check passes when the observed count is within six standard deviations of
the stated value or bound.

    python3 orbit_sketch_shift_circulant.py            fixed random cases
    python3 orbit_sketch_shift_circulant.py 12345      other random cases
"""
import sys, random, itertools
from fractions import Fraction
from math import sqrt
from operator import mul

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 2026)
CHECKS = FAILED = 0


def check(ok, text):
    global CHECKS, FAILED
    CHECKS += 1
    FAILED += not ok
    print("   check: %s -- %s" % (text, "ok" if ok else "FAILED"))


def at_most(count, trials, bound):       # sampled: count <= bound * trials, up to six standard deviations
    return count <= bound * trials + 6 * sqrt(trials * bound * (1 - bound)) + 1e-9


# ------------------------------------------------------------ linear algebra over a prime field
def mm(A, B, p):
    Bt = list(zip(*B))
    return [[sum(map(mul, r, c)) % p for c in Bt] for r in A]


def det(M, p):
    k = len(M)
    if k == 1:
        return M[0][0] % p
    if k == 2:
        return (M[0][0] * M[1][1] - M[0][1] * M[1][0]) % p
    if k == 3:
        (a, b, c), (d, e, f), (g, h, i) = M
        return (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) % p
    M = [[x % p for x in r] for r in M]
    dt = 1
    for i in range(k):
        piv = next((r for r in range(i, k) if M[r][i]), None)
        if piv is None:
            return 0
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
            dt = -dt
        dt = dt * M[i][i] % p
        inv = pow(M[i][i], p - 2, p)
        for r in range(i + 1, k):
            c = M[r][i] * inv % p
            if c:
                M[r] = [(a - c * b) % p for a, b in zip(M[r], M[i])]
    return dt % p


def rank(M, p):
    M = [list(r) for r in M]
    rk = 0
    for c in range(len(M[0]) if M else 0):
        piv = next((i for i in range(rk, len(M)) if M[i][c]), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][c], p - 2, p)
        for i in range(len(M)):
            if i != rk and M[i][c]:
                k = M[i][c] * inv % p
                M[i] = [(a - k * b) % p for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk


def inverse(M, p):
    n = len(M)
    W = [list(r) + [int(i == j) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        piv = next(i for i in range(c, n) if W[i][c])
        W[c], W[piv] = W[piv], W[c]
        inv = pow(W[c][c], p - 2, p)
        W[c] = [x * inv % p for x in W[c]]
        for i in range(n):
            if i != c and W[i][c]:
                k = W[i][c]
                W[i] = [(a - k * b) % p for a, b in zip(W[i], W[c])]
    return [r[n:] for r in W]


def nullspace(M, cols, p):
    """A basis (list of vectors of length cols) of the vectors x with M x = 0."""
    M = [list(r) for r in M]
    piv_cols, rk = [], 0
    for c in range(cols):
        piv = next((i for i in range(rk, len(M)) if M[i][c]), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][c], p - 2, p)
        M[rk] = [x * inv % p for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c]:
                k = M[i][c]
                M[i] = [(a - k * b) % p for a, b in zip(M[i], M[rk])]
        piv_cols.append(c)
        rk += 1
    basis = []
    for f in range(cols):
        if f in piv_cols:
            continue
        x = [0] * cols
        x[f] = 1
        for i, c in enumerate(piv_cols):
            x[c] = (-M[i][f]) % p
        basis.append(x)
    return basis


def low_rank(n, r, p):
    while True:
        B = [[rng.randrange(p) for _ in range(r)] for _ in range(n)]
        C = [[rng.randrange(p) for _ in range(n)] for _ in range(r)]
        A = mm(B, C, p)
        if rank(A, p) == r:
            return A


def krylov(g, s, rows, p):
    """Rows t^j h mod g for j < rows: the matrix O_rows(Z, s) for Z the transpose of the companion matrix of g.
    g is monic, lowest coefficient first; h has coefficient vector s."""
    n = len(g) - 1
    out, row = [], list(s)
    for _ in range(rows):
        out.append(row)
        top = row[-1]
        row = [(-top * g[0]) % p] + [(row[i - 1] - top * g[i]) % p for i in range(1, n)]
    return out


def krylov_companion(g, s, rows, p):
    """Rows s C^j for j < rows, C the companion matrix of g itself.  The rows are the successive states of the
    shift register with characteristic polynomial g started in the state s."""
    n = len(g) - 1
    out, row = [], list(s)
    for _ in range(rows):
        out.append(row)
        row = row[1:] + [(-sum(map(mul, row, g[:n]))) % p]
    return out


def binomial(n, f, p):                   # t^n - f
    return [(-f) % p] + [0] * (n - 1) + [1]


def shift(n):                            # t^n
    return [0] * n + [1]


def all_subspaces(n, k, p):               # reduced column echelon matrices: one n x k basis matrix for each subspace
    for piv in itertools.combinations(range(n), k):
        free = [(i, j) for j in range(k) for i in range(piv[j] + 1, n) if i not in piv]
        for vals in itertools.product(range(p), repeat=len(free)):
            B = [[0] * k for _ in range(n)]
            for j in range(k):
                B[piv[j]][j] = 1
            for (i, j), v in zip(free, vals):
                B[i][j] = v
            yield B


def span_of(vectors, n):                  # the n x k matrix whose columns are the given vectors (1-based supports)
    return [[int(i + 1 in v) for v in vectors] for i in range(n)]


# ------------------------------------------------------------ polynomials over a prime field
def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def pmod(a, g, p):
    a = list(a)
    n = len(g) - 1
    inv = pow(g[-1], p - 2, p)
    for i in range(len(a) - 1, n - 1, -1):
        c = a[i] * inv % p
        if c:
            for j in range(n + 1):
                a[i - n + j] = (a[i - n + j] - c * g[j]) % p
    return trim(a[:n])


def pmul(a, b, p):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
    return r


def ppow(a, e, g, p):
    r = [1]
    while e:
        if e & 1:
            r = pmod(pmul(r, a, p), g, p)
        a = pmod(pmul(a, a, p), g, p)
        e >>= 1
    return r


def pgcd(a, b, p):
    a, b = trim(a), trim(b)
    while b:
        inv = pow(b[-1], p - 2, p)
        b = [x * inv % p for x in b]
        a, b = b, pmod(a, b, p)
    return a


def irreducible(g, p):                   # no factor of degree at most n/2
    n = len(g) - 1
    y = [0, 1]
    for _ in range(n // 2):
        y = ppow(y, p, g, p)
        d = y[:] + [0] * (2 - len(y))
        d[1] = (d[1] - 1) % p
        if len(pgcd(g, trim(d), p)) > 1:
            return False
    return True


def order(f, p):
    e, y = 1, f % p
    while y != 1:
        y = y * f % p
        e += 1
    return e


def prime_factors(n):
    out, d = [], 2
    while n > 1:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    return out


def primitive_root(p):
    return next(g for g in range(2, p) if order(g, p) == p - 1)


def random_irreducible(n, p):
    while True:
        g = [rng.randrange(p) for _ in range(n)] + [1]
        if g[0] and irreducible(g, p):
            return g


def is_unit(g, s, p):                    # the seed polynomial is coprime to g: O_n(Z, s) is nonsingular
    h = trim(s)
    return bool(h) and len(pgcd(g, h, p)) == 1


def pdiv(a, f, p):                       # the quotient of a by the monic f, when f divides a
    a, d = list(a), len(f) - 1
    q = [0] * (len(a) - d)
    for i in range(len(a) - 1, d - 1, -1):
        c = a[i]
        q[i - d] = c
        if c:
            for j in range(d + 1):
                a[i - d + j] = (a[i - d + j] - c * f[j]) % p
    return q


def distinct_factor_degrees(g, p):
    """The degrees of the distinct monic irreducible factors of g, by trial division in order of degree."""
    g, degs, d = list(g), [], 1
    while len(g) > 1:
        if 2 * d > len(g) - 1:
            degs.append(len(g) - 1)          # no factor of degree below d is left, so what is left is irreducible
            break
        for low in itertools.product(range(p), repeat=d):
            f = list(low) + [1]              # a divisor of degree d is irreducible: smaller factors were removed
            if len(g) - 1 >= d and not pmod(g, f, p):
                degs.append(d)
                while len(g) - 1 >= d and not pmod(g, f, p):
                    g = pdiv(g, f, p)
        d += 1
    return degs


def nu(g, p):                            # the probability that a uniform seed is singular, by the product formula
    out = Fraction(1)
    for d in distinct_factor_degrees(g, p):
        out *= 1 - Fraction(1, p ** d)
    return 1 - out


def beta(g, k, p):
    """beta_k(Z) for Z the transposed companion matrix of g, by its definition: the sum over the nonzero c of
    degree below k of q^(dim ker c(Z) - k), divided by q - 1; here dim ker c(Z) = deg gcd(c, g)."""
    tot = Fraction(0)
    for c in itertools.product(range(p), repeat=k):
        if any(c):
            tot += Fraction(p ** (len(pgcd(g, c, p)) - 1), p ** k)
    return tot / (p - 1)


# ------------------------------------------------------------ counting the seeds that fail on a subspace
def failures(g, k, p, seeds, units, Os):
    """For every subspace of dimension k: (number of failing seeds, number of failing nonsingular seeds, basis)."""
    n = len(g) - 1
    for B in all_subspaces(n, k, p):
        Bt = list(zip(*B))
        bad = bad_units = 0
        for s, O, u in zip(seeds, Os, units):
            if det([[sum(map(mul, row, c)) for c in Bt] for row in O], p) == 0:
                bad += 1
                bad_units += u
        yield bad, bad_units, B


def setup(g, k, p):
    n = len(g) - 1
    seeds = list(itertools.product(range(p), repeat=n))
    units = [is_unit(g, s, p) for s in seeds]
    Os = [krylov(g, s, k, p) for s in seeds]
    return seeds, units, Os


def frac(x):
    x = Fraction(x)
    return "%d/%d" % (x.numerator, x.denominator)


# ------------------------------------------------------------ 1. few small factors: the circulant
def part_1():
    print("1. FEW SMALL FACTORS: THE CIRCULANT  (Corollary 18)")
    print("   g = t^n - 1 with n coprime to q; m is the least order of q modulo a prime factor of n.")
    cases = bad = 0
    for p in (2, 3, 5, 7, 11, 13):
        for n in range(2, 14):
            if n % p == 0:
                continue
            m = min(order(p % l, l) for l in prime_factors(n))
            g = binomial(n, 1, p)
            for k in range(2, m + 1):
                if p ** k > 3000:
                    break
                cases += 1
                bad += beta(g, k, p) != (2 - Fraction(1, p) - Fraction(p, p ** k)) / (p - 1)
    check(bad == 0, "beta_k = (2 - 1/q - q^(1-k))/(q-1) for 2 <= k <= m, in %d cases, from the definition of beta_k" % cases)

    print("   Largest failure probability over every subspace, every seed (n prime, q a primitive root modulo n):")
    print("     q  n  k   worst      beta_k     1-(1-1/q)^2   no small factor: (1-q^-k)/(q-1)")
    ok_beta = ok_two = True
    nsub = 0
    for p, n in ((2, 3), (2, 5), (3, 5), (5, 3)):
        g = binomial(n, 1, p)
        m = min(order(p % l, l) for l in prime_factors(n))
        for k in range(1, m + 1):
            seeds, units, Os = setup(g, k, p)
            worst = 0
            for b, bu, B in failures(g, k, p, seeds, units, Os):
                worst = max(worst, b)
                nsub += 1
            bk = beta(g, k, p)
            ok_beta &= Fraction(worst, p ** n) <= bk
            two = 1 - (1 - Fraction(1, p)) ** 2
            if k == 2:
                ok_two &= Fraction(worst, p ** n) == two
            print("    %2d %2d %2d   %-9s  %-9s  %-12s  %s" % (p, n, k, frac(Fraction(worst, p ** n)), frac(bk),
                                                              frac(two) if k == 2 else "", frac((1 - Fraction(1, p ** k)) / (p - 1))))
    check(ok_beta, "the circulant never fails more often than beta_k, on any of %d subspaces" % nsub)
    check(ok_two, "for k = 2 its worst case is exactly 1 - (1 - 1/q)^2, about twice the bound without small factors")

    # the general bound by the number of divisors of low degree
    cases = bad = 0
    for p, n in ((2, 5), (2, 6), (3, 4), (5, 3)):
        for _ in range(12):
            g = [rng.randrange(p) for _ in range(n)] + [1]
            for k in range(1, n):
                divisors = 0                      # monic divisors of g of degree below k
                for d in range(k):
                    for low in itertools.product(range(p), repeat=d):
                        divisors += not pmod(g, list(low) + [1], p)
                cases += 1
                bad += not beta(g, k, p) < Fraction(divisors, p - 1)
    check(bad == 0, "beta_k is below (number of monic divisors of degree below k)/(q-1), for %d pairs (g, k)" % cases)

    # two sides, F_5, n = 3, circulant on both sides: every pair of seeds
    p, n = 5, 3
    g = binomial(n, 1, p)
    seeds = list(itertools.product(range(p), repeat=n))
    rows = [krylov(g, s, 2, p) for s in seeds]
    u = [1, 1, 1]                                         # the eigenvector of the circulant for the factor t - 1
    special = [[[(u[a] * (b == i) + (a == i) * u[b]) % p for b in range(n)] for a in range(n)] for i in range(n)]
    special.append([[(u[a] * (b == 0) + (a == 1) * u[b]) % p for b in range(n)] for a in range(n)])
    mats = [("built from the eigenvector (1,1,1)", A) for A in special] + \
           [("random, rank 2 or 3", low_rank(n, rng.choice((2, 3)), p)) for _ in range(6)]
    worst, bound = 0, 2 * beta(g, 2, p)
    for name, A in mats:
        cnt = 0
        for L in rows:
            LA = mm(L, A, p)
            for Rr in rows:
                cnt += det([[sum(map(mul, x, c)) for c in Rr] for x in LA], p) == 0
        worst = max(worst, cnt)
    print("   Two sides, F_5, n = 3, %d matrices, all %d pairs of seeds: the minor of order 2 vanishes for at most"
          % (len(mats), len(seeds) ** 2))
    print("     %d pairs (%.3f); bound 2 beta_2 = %.3f; (1 - (1 - 1/q)^4 = %.3f)"
          % (worst, worst / len(seeds) ** 2, bound, 1 - (1 - 1 / p) ** 4))
    check(Fraction(worst, len(seeds) ** 2) <= bound, "two-sided: the minor of order 2 fails with probability at most 2 beta_2 < 4/(q-1)")
    print()


# ------------------------------------------------------------ 2. nonsingular seeds
def dual_subspace(g, B, p):
    """The subspace W-dagger of Theorem 19 (iv): N = left annihilator of B, N-dagger = its orthogonal for the
    form (a, b) -> coefficient of t^(n-1) in ab mod g, and W-dagger = the inputs annihilated by N-dagger."""
    n = len(g) - 1
    N = nullspace(list(zip(*B)), n, p)                     # row vectors u with uB = 0
    G = [[(pmod([0] * (i + j) + [1], g, p) + [0] * n)[n - 1] for j in range(n)] for i in range(n)]
    Nd = nullspace(mm(N, G, p), n, p)                      # b with a G b = 0 for all a in N
    Wd = nullspace(Nd, n, p)                               # x with b x = 0 for all b in N-dagger
    return [list(r) for r in zip(*Wd)]


def part_2():
    print("2. NONSINGULAR SEEDS  (Theorem 19)")
    print("   A seed is nonsingular when O_n(Z, s) is nonsingular.  For every monic g of degree n and every subspace:")
    total = sub = 0
    ok_i = ok_ii = ok_units = ok_dual = True
    dual_cases = 0
    for p, n in ((2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3), (5, 2)):
        for low in itertools.product(range(p), repeat=n):
            g = list(low) + [1]
            total += 1
            v = nu(g, p)
            for k in range(1, n + 1):
                seeds, units, Os = setup(g, k, p)
                ok_units &= Fraction(len(seeds) - sum(units), len(seeds)) == v
                bound = (p ** k - 1) * (p ** (n - k) - 1) // (p - 1)
                with_dual = k < n and (p, n) in ((2, 3), (2, 4), (3, 3))
                Od = [krylov(g, s, n - k, p) for s in seeds] if with_dual else None
                for b, bu, B in failures(g, k, p, seeds, units, Os):
                    sub += 1
                    ok_i &= bu <= bound
                    ok_ii &= Fraction(b, p ** n) <= v + Fraction(bound, p ** n)
                    if with_dual:
                        Bd = dual_subspace(g, B, p)
                        dual_cases += 1
                        if len(Bd) != n or len(Bd[0]) != n - k:
                            ok_dual = False                  # the dual subspace must have dimension n - k
                        else:
                            Bdt = list(zip(*Bd))
                            bud = sum(u and det([[sum(map(mul, row, c)) for c in Bdt] for row in O], p) == 0
                                      for O, u in zip(Od, units))
                            ok_dual &= bud == bu
    print("   %d polynomials g over F_2, F_3, F_5 with n <= 5, %d subspaces in all." % (total, sub))
    check(ok_units, "(ii) the singular seeds are the fraction 1 - prod(1 - q^(-deg p)) over the irreducible factors of g")
    check(ok_i, "(i) at most (q^k - 1)(q^(n-k) - 1)/(q - 1) nonsingular seeds fail on a subspace of dimension k")
    check(ok_ii, "(ii) a uniform seed fails with probability at most nu + (q^k - 1)(q^(n-k) - 1)/((q - 1) q^n)")
    check(ok_dual, "(iv) duality: as many nonsingular seeds fail on W as on the dual subspace of dimension n - k (%d cases)" % dual_cases)

    cases = bad = 0
    for p, n in ((7, 3), (5, 4), (3, 5)):
        for _ in range(6):
            g = [rng.randrange(p) for _ in range(n)] + [1]
            if rng.random() < 0.5:                       # force small factors: g = t (t - 1) * (random)
                g = pmul(pmul([0, 1], [p - 1, 1], p), [rng.randrange(p) for _ in range(n - 2)] + [1], p)
            v = nu(g, p)
            for k in range(1, n):
                seeds, units, Os = setup(g, k, p)
                B = [[rng.randrange(p) for _ in range(k)] for _ in range(n)]
                if rank(B, p) < k:
                    continue
                Bt = list(zip(*B))
                bu = sum(u and det([[sum(map(mul, row, c)) for c in Bt] for row in O], p) == 0 for O, u in zip(Os, units))
                cases += 1
                bad += bu > (p ** k - 1) * (p ** (n - k) - 1) // (p - 1)
    check(bad == 0, "(i) again for %d random pairs (g, W) over F_7 (n = 3), F_5 (n = 4), F_3 (n = 5), half of them with factors t and t - 1" % cases)
    print()


# ------------------------------------------------------------ 3. the shift
def part_3():
    print("3. THE SHIFT: g = t^n, TRIANGULAR TOEPLITZ MATRICES  (Theorem 19 (iii), Proposition 21)")
    print("   Largest failure probability over EVERY subspace of dimension k; j = min(k, n-k).")
    print("     q  n  k   uniform seeds   bound 2/q - q^(-1-j)   first entry 1   bound (1 - q^-j)/(q-1)")
    ok_all = ok_unit = ok_sharp = True
    nsub = 0
    table = {}
    for p, n in ((2, 3), (2, 4), (2, 5), (2, 6), (3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (7, 3)):
        g = shift(n)
        for k in range(1, n):
            seeds, units, Os = setup(g, k, p)
            j = min(k, n - k)
            worst = worst_u = 0
            for b, bu, B in failures(g, k, p, seeds, units, Os):
                nsub += 1
                worst, worst_u = max(worst, b), max(worst_u, bu)
                tail = B[k:]                                 # N meets t^k R in a space of dimension n - k - rank(tail)
                dim = (n - k) - rank(tail, p)
                ok_sharp &= bu <= p ** (k - 1) * (p ** (n - k) - p ** dim)
            b_all = Fraction(2, p) - Fraction(1, p ** (1 + j))
            b_unit = (1 - Fraction(1, p ** j)) / (p - 1)
            w_all, w_unit = Fraction(worst, p ** n), Fraction(worst_u, (p - 1) * p ** (n - 1))
            ok_all &= w_all <= b_all
            ok_unit &= w_unit <= b_unit
            table[p, n, k] = (w_all, w_unit)
            print("    %2d %2d %2d   %-14s  %-20s  %-14s  %s" % (p, n, k, frac(w_all), frac(b_all), frac(w_unit), frac(b_unit)))
    check(ok_all, "uniform seeds: the failure probability is at most 2/q - q^(-1-j) < 2/q on each of %d subspaces" % nsub)
    check(ok_unit, "seeds with first entry 1: at most (1 - q^(-j))/(q - 1) < 1/(q - 1)")
    check(ok_sharp, "the count behind both: at most q^(k-1) (q^(n-k) - |N meet t^k R|) nonsingular seeds fail")
    k1 = all(table[p, n, 1][0] == Fraction(1, p) for (p, n, k) in table if k == 1)
    k2 = all(table[p, n, 2][0] == Fraction(2, p) - Fraction(1, p ** 2) for (p, n, k) in table if k == 2 and n >= 3)
    k3 = all(table[p, n, 3][0] == Fraction(2, p) - Fraction(1, p ** 3) for (p, n, k) in table if k == 3 and n >= 5)
    check(k1 and k2 and k3, "worst cases found: 1/q for k = 1, 2/q - 1/q^2 for k = 2, 2/q - 1/q^3 for k = 3 and n >= 5")
    att = all(table[p, n, k][0] == Fraction(2, p) - Fraction(1, p ** (1 + min(k, n - k)))
              for (p, n, k) in table if n <= 2 * k - 1)
    check(att, "the bound 2/q - q^(-1-j) is attained whenever n <= 2k - 1")

    print("   Proposition 21, explicit subspaces, every seed:")
    ok1 = ok2 = ok3 = True
    c1 = c2 = c3 = 0
    for p, k, n in ((2, 2, 3), (3, 2, 4), (5, 2, 5), (7, 2, 3), (11, 2, 3), (13, 2, 3), (3, 3, 5), (5, 3, 4), (2, 4, 7), (3, 4, 5)):
        B = span_of([{i} for i in range(1, k)] + [{n}], n)
        seeds, units, Os = setup(shift(n), k, p)
        bad = sum(det(mm(O, B, p), p) == 0 for O in Os)
        c1 += 1
        ok1 &= bad == 2 * p ** (n - 1) - p ** (n - 2)
    check(ok1, "(1) span(e_1, ..., e_(k-1), e_n) fails for exactly the fraction 2/q - 1/q^2 of the seeds (%d cases, q up to 13)" % c1)
    for p, k, n in ((2, 3, 5), (3, 3, 5), (5, 3, 5), (7, 3, 5), (11, 3, 5), (2, 3, 7), (3, 3, 6), (2, 4, 6), (3, 4, 6), (5, 4, 6), (2, 5, 8), (3, 5, 7)):
        B = span_of([{i} for i in range(1, k - 1)] + [{k - 1, k + 2}, {k, k + 1}], n)
        seeds, units, Os = setup(shift(n), k, p)
        bad = bad_u = 0
        for s, O in zip(seeds, Os):
            z = det(mm(O, B, p), p) == 0
            bad += z
            bad_u += z and s[0] == 1
        c2 += 1
        ok2 &= bad == 2 * p ** (n - 1) - p ** (n - 3)
        ok3 &= bad_u == p ** (n - 2) + p ** (n - 3)
    check(ok2, "(2) span(e_1, ..., e_(k-2), e_(k-1) + e_(k+2), e_k + e_(k+1)) fails for exactly 2/q - 1/q^3 (%d cases, q up to 11)" % c2)
    check(ok3, "    and for exactly 1/q + 1/q^2 of the seeds with first entry 1, in the same cases")
    for p in (2, 3, 5, 7, 11, 13):
        n, k = 4, 2
        B = span_of([{1, 4}, {2, 3}], n)
        bad_u = sum(det(mm(krylov(shift(n), (1,) + s, k, p), B, p), p) == 0 for s in itertools.product(range(p), repeat=n - 1))
        c3 += 1
        ok3 &= bad_u == p ** 2 + p
    check(ok3, "    span(e_1 + e_4, e_2 + e_3), k = 2, n = 4: 1/q + 1/q^2 = (1 - q^-2)/(q - 1), the bound, for q = 2, ..., 13")

    # Corollary 22: Jacobi-Trudi determinants det(h_(lam_i - i + j)), h_0 = 1, h_1, h_2, ... uniform
    def partitions(k, w):                                 # k positive parts, the largest at most w
        return [lam for lam in itertools.product(range(w, 0, -1), repeat=k) if all(a >= b for a, b in zip(lam, lam[1:]))]

    def zero_fraction(lam, p):
        k, n = len(lam), len(lam) + lam[0]
        zero = 0
        for hs in itertools.product(range(p), repeat=n - 1):
            h = (1,) + hs
            zero += det([[h[lam[i] - i + j] if lam[i] - i + j >= 0 else 0 for j in range(k)] for i in range(k)], p) == 0
        return Fraction(zero, p ** (n - 1))

    ok_minor = True
    for _ in range(200):
        p = rng.choice((2, 3, 5, 7))
        k, w = rng.randrange(1, 5), rng.randrange(1, 5)
        lam = rng.choice(partitions(k, w))
        n = k + lam[0]
        h = [1] + [rng.randrange(p) for _ in range(n - 1)]
        jt = det([[h[lam[i] - i + j] if lam[i] - i + j >= 0 else 0 for j in range(k)] for i in range(k)], p)
        cols = [lam[k - 1 - b] + b for b in range(k)]       # the minor of T_k(h) on these columns
        T = krylov(shift(n), h, k, p)
        ok_minor &= jt == det([[row[c] for c in cols] for row in T], p)
    check(ok_minor, "Corollary 22: the Jacobi-Trudi determinant of a partition with k parts is a minor of the triangular "
                    "Toeplitz matrix with k rows and first row (1, h_1, h_2, ...) (200 random cases)")
    ok_jt = True
    shapes = 0
    largest = {}
    for p, kmax, wmax in ((2, 4, 4), (3, 3, 3), (5, 2, 2)):
        for k in range(1, kmax + 1):
            for lam in partitions(k, wmax):
                shapes += 1
                z = zero_fraction(lam, p)
                j = min(k, lam[0])
                ok_jt &= Fraction(1, p) <= z <= (1 - Fraction(1, p ** j)) / (p - 1)
                largest[p] = max(largest.get(p, 0), z)
    print("   Jacobi-Trudi determinants, every value of h_1, h_2, ...: the largest probability of a zero over the shapes tried is")
    print("     " + ", ".join("%s over F_%d (1/(q-1) = %s)" % (frac(largest[p]), p, frac(Fraction(1, p - 1))) for p in sorted(largest)))
    check(ok_jt, "the determinant vanishes with probability at most q^-1 + ... + q^-j, j = min(k, lam_1), and at least 1/q "
                 "(%d shapes over F_2, F_3, F_5)" % shapes)
    exact = True
    for p in (2, 3, 5):
        for lam in ((3, 1, 1), (2, 2), (3, 3), (2, 1), (3, 2, 1)):                 # hooks, rectangles, staircases
            exact &= zero_fraction(lam, p) == Fraction(1, p)
        exact &= zero_fraction((3, 2), p) == 1 - (1 - Fraction(1, p)) * (1 - Fraction(1, p ** 2))
    for p in (2, 3):                                                               # the shape (4,4,2,2)
        extra = (p - 1) * (p * p - p + p % 2)
        exact &= zero_fraction((4, 4, 2, 2), p) == Fraction(p ** 4 + extra, p ** 5)
    check(exact, "the values agree with those of Anzis and others for hooks, rectangles, staircases, (3,2) and (4,4,2,2)")
    print()
    return table


# ------------------------------------------------------------ 4. two sides
def minors_count(g, g2, A, p, r, first_one=False):
    """Over all pairs of seeds: for i = 1..r the number of pairs with P_i = 0, and the number with some P_i = 0."""
    n = len(A)
    seeds = [s for s in itertools.product(range(p), repeat=n) if not first_one or s[0] == 1]
    lefts = [mm(krylov(g, s, r, p), A, p) for s in seeds]
    rights = [krylov(g2, s, r, p) for s in seeds]
    zero = [0] * (r + 1)
    some = 0
    for LA in lefts:
        for Rr in rights:
            M = [[sum(map(mul, x, c)) for c in Rr] for x in LA]
            any_zero = False
            for i in range(1, r + 1):
                if det([row[:i] for row in M[:i]], p) == 0:
                    zero[i] += 1
                    any_zero = True
            some += any_zero
    return zero, some, len(seeds) ** 2


def part_4():
    print("4. TWO SIDES  (Theorem 20, Proposition 21)")
    print("   P_i is the leading minor of order i of O_n(Z, s) A O_n(Z', s')^T.")
    ok = True
    cases = 0
    for p, n in ((2, 3), (3, 3), (5, 3), (7, 3), (2, 4), (3, 4), (5, 4), (2, 5), (3, 5)):
        A = [[0] * n for _ in range(n)]
        A[0][n - 1] = A[n - 1][0] = 1
        zero, some, total = minors_count(shift(n), shift(n), A, p, 2)
        cases += 1
        ok &= total - some == (p - 1) ** 5 * p ** (2 * n - 5) and total - zero[2] == (p - 1) ** 4 * p ** (2 * n - 4)
    check(ok, "Proposition 21 (3): for A = e_1 e_n^T + e_n e_1^T and the shift, P_1 and P_2 are both nonzero for exactly "
              "the fraction (1 - 1/q)^5 of the pairs, and P_2 for (1 - 1/q)^4 (%d cases, every pair of seeds)" % cases)

    ok = True
    cases = 0
    for p, n, r in ((3, 4, 2), (5, 4, 2), (7, 4, 2), (2, 6, 3), (3, 6, 3), (2, 8, 4)):
        J = [[int(i + j == n - 1) for j in range(n)] for i in range(n)]
        zero, some, total = minors_count(shift(n), shift(n), J, p, r, first_one=True)
        cases += 1
        ok &= (total - some) * p ** r == total * (p - 1) ** r
    check(ok, "Proposition 21 (4): for the exchange matrix, seeds with first entry 1 and 2r <= n, the minors P_1, ..., P_r "
              "are all nonzero for exactly the fraction (1 - 1/q)^r of the pairs (%d cases)" % cases)

    # every matrix A over F_2 with n = 3
    p, n = 2, 3
    worst2 = 0
    for bits in itertools.product(range(p), repeat=n * n):
        A = [list(bits[i * n:(i + 1) * n]) for i in range(n)]
        if rank(A, p) >= 2:
            zero, some, total = minors_count(shift(n), shift(n), A, p, 2)
            worst2 = max(worst2, some)
    check(worst2 == 62, "over F_2 with n = 3 and EVERY matrix of rank at least 2, the two minors fail together for at most "
                        "62 of 64 pairs, the value 1 - (1 - 1/q)^5 of Proposition 21 (3)")

    # the bounds of Theorem 20 for the shift, on a set of matrices, every pair of seeds
    ok_uniform = ok_unit = ok_all = ok_all_unit = True
    nmat = 0
    largest = {}
    for p, n, count in ((5, 3, 14), (7, 3, 3)):
        g = shift(n)
        mats = []
        A = [[0] * n for _ in range(n)]
        A[0][n - 1] = A[n - 1][0] = 1
        mats.append(A)
        mats.append([[int(i + j == n - 1) for j in range(n)] for i in range(n)])
        while len(mats) < count:
            mats.append(low_rank(n, rng.choice((2, 3)), p))
        for A in mats:
            nmat += 1
            for first_one in (False, True):
                zero, some, total = minors_count(g, g, A, p, 2, first_one)
                for i in (1, 2):
                    j = min(i, n - i)
                    if first_one:
                        ok_unit &= Fraction(zero[i], total) <= 2 * (1 - Fraction(1, p ** j)) / (p - 1)
                    else:
                        ok_uniform &= Fraction(zero[i], total) <= 2 * (Fraction(2, p) - Fraction(1, p ** (1 + j)))
                if first_one:
                    ok_all_unit &= Fraction(some, total) < Fraction(2 * 2, p - 1)
                else:
                    ok_all &= Fraction(some, total) < Fraction(4 * 2 - 2, p)
                key = (p, first_one)
                largest[key] = max(largest.get(key, 0), Fraction(some, total))
    print("   The shift on both sides, %d matrices over F_5 and F_7 (n = 3), every pair of seeds, r = 2:" % nmat)
    for p in (5, 7):
        print("     F_%d: some minor vanishes for at most %.3f of the pairs (bound (4r-2)/q = %.3f; bound of 1991, r(r+1)/q = %.3f);"
              % (p, largest[p, False], 6 / p, 6 / p))
        print("          with first entries 1: at most %.3f (bound 2r/(q-1) = %.3f)" % (largest[p, True], 4 / (p - 1)))
    check(ok_uniform, "uniform seeds: each P_i vanishes with probability at most 2 (2/q - q^(-1-j)) < 4/q")
    check(ok_unit, "first entries 1 (the preconditioner of Kaltofen and Saunders): at most 2 (1 - q^(-j))/(q - 1) < 2/(q - 1)")
    check(ok_all and ok_all_unit, "all minors up to r: failure below (4r - 2)/q, and below 2r/(q - 1) with first entries 1")

    # general moduli, and the Hankel matrix of a Krylov sequence (A = I, second matrix the transpose of the first)
    p, n = 5, 3
    ok_gen = ok_hankel = True
    cases = 0
    seeds = list(itertools.product(range(p), repeat=n))

    def eps(g, i):
        return min(beta(g, i, p), nu(g, p) + Fraction((p ** i - 1) * (p ** (n - i) - 1), (p - 1) * p ** n))

    for trial in range(10):
        g = [rng.randrange(p) for _ in range(n)] + [1]
        g2 = [rng.randrange(p) for _ in range(n)] + [1]
        if trial % 3 == 0:
            g = pmul([0, 1], [rng.randrange(p), rng.randrange(p), 1], p)        # a factor t
        A = low_rank(n, rng.choice((2, 3)), p)
        zero, some, total = minors_count(g, g2, A, p, 2)
        cases += 1
        for i in (1, 2):
            ok_gen &= Fraction(zero[i], total) <= eps(g, i) + eps(g2, i)
        # Hankel: entries s Z^(u+v) x; rows s Z^u, columns Z^v x = (x^T (Z^T)^v)^T, Z^T the companion matrix of g
        lefts = [krylov(g, s, 2, p) for s in seeds]
        rights = [krylov_companion(g, s, 2, p) for s in seeds]
        zero = [0, 0, 0]
        for L in lefts:
            for Rr in rights:
                M = [[sum(map(mul, x, c)) for c in Rr] for x in L]
                ok_hankel &= (M[0][1] - M[1][0]) % p == 0
                zero[1] += M[0][0] % p == 0
                zero[2] += det(M, p) == 0
        for i in (1, 2):
            ok_hankel &= Fraction(zero[i], len(seeds) ** 2) <= 2 * eps(g, i)
    check(ok_gen, "Theorem 20 for %d random pairs of moduli over F_5: P_i vanishes with probability at most eps_i(Z) + eps_i(Z')" % cases)
    check(ok_hankel, "Remark 8: with A = I and the transposed matrix on the right the product is the Hankel matrix of s Z^i x, "
                     "and its minors obey the same bound")
    print()


# ------------------------------------------------------------ 5. recovery: more rows, and a check
def rebuild(LA, AR, core, p):
    """From the sketches alone: the rank of L A R and the matrix (A R_J)(L_I A R_J)^-1 (L_I A)."""
    rk = rank(core, p)
    n = len(AR)
    if rk == 0:
        return 0, [[0] * n for _ in range(n)]
    I = next(c for c in itertools.combinations(range(len(core)), rk) if rank([core[i] for i in c], p) == rk)
    sub = [core[i] for i in I]
    J = next(c for c in itertools.combinations(range(len(core[0])), rk) if det([[row[j] for j in c] for row in sub], p))
    mid = inverse([[row[j] for j in J] for row in sub], p)
    return rk, mm(mm([[row[j] for j in J] for row in AR], mid, p), [LA[i] for i in I], p)


def part_5():
    print("5. RECOVERY FROM TWO SKETCHES: MORE ROWS, AND A CHECK  (Corollary 15, items (iv) to (vi))")
    print("   L = O_k(Z, s), R = O_k(Z, s')^T, sketches LA and AR; the rank found is rank(LAR).")
    # (a) every pair of seeds over F_3, n = 4: the rebuilt matrix and the check
    p, n = 3, 4
    g = next(g for g in ([a, b, c, d, 1] for a in range(1, p) for b in range(p) for c in range(p) for d in range(p))
             if irreducible(g, p))
    seeds = list(itertools.product(range(p), repeat=n))
    ok_rank = ok_exact = ok_check = True
    pairs = 0
    for r, k in ((1, 2), (2, 2), (2, 3), (3, 3)):
        A = low_rank(n, r, p)
        Ls = [krylov(g, s, k, p) for s in seeds]
        LAs = [mm(L, A, p) for L in Ls]
        Rs = [[list(c) for c in zip(*L)] for L in Ls]
        ARs = [mm(A, R, p) for R in Rs]
        rkL = [rank(X, p) for X in LAs]
        rkR = [rank(Y, p) for Y in ARs]
        for a, (L, LA) in enumerate(zip(Ls, LAs)):
            for b, (R, AR) in enumerate(zip(Rs, ARs)):
                core = mm(LA, R, p)
                rk, Ah = rebuild(LA, AR, core, p)
                pairs += 1
                ok_rank &= (rk == r) == (rkL[a] == r and rkR[b] == r) and rk <= r
                ok_exact &= (Ah == A) == (rk == r)
                passes = mm(L, Ah, p) == LA and mm(Ah, R, p) == AR
                ok_check &= passes == (rkL[a] == rk and rkR[b] == rk)
    check(ok_rank, "(iv) rank(LAR) = r exactly when rank(LA) = r and rank(AR) = r, and never more (%d pairs of seeds, F_3, n = 4)" % pairs)
    check(ok_exact, "(ii) the rebuilt matrix equals A exactly when the rank is found")
    check(ok_check, "(v) the rebuilt matrix reproduces both sketches exactly when rank(LA) = rank(AR) = rank(LAR)")

    # (b) F_5, n = 4, modulus t^4 - 2: every pair of seeds; how often an attempt fails, and fails silently
    p, n = 5, 4
    g = binomial(n, 2, p)
    seeds = list(itertools.product(range(p), repeat=n))
    lam = [1, 2]
    U = [[pow(l, j, p) for l in lam] for j in range(n)]
    mats = [("a matrix built from two eigenvectors of the circulant", mm(U, list(zip(*U)), p), 2),
            ("a random matrix of rank 2", low_rank(n, 2, p), 2)]
    print("   Every pair of seeds, F_5, n = 4, modulus t^4 - 2, rank 2 (%d pairs):" % len(seeds) ** 2)
    print("     input                                                   k   fails    caught by the check   silent   bounds: fail, silent")
    ok_fail = ok_silent = ok_prod = True
    for name, A, r in mats:
        for k in (2, 3):
            Ls = [krylov(g, s, k, p) for s in seeds]
            rkL = [rank(mm(L, A, p), p) for L in Ls]
            rkR = [rank(mm(A, [list(c) for c in zip(*L)], p), p) for L in Ls]
            good_L, good_R = sum(x == r for x in rkL), sum(x == r for x in rkR)
            total = len(seeds) ** 2
            fails = total - good_L * good_R                       # by (iv)
            LAs = [mm(L, A, p) for L in Ls]
            if k == 2 and name.startswith("a matrix built"):      # once, count the failures pair by pair
                direct = 0
                for LA in LAs:
                    for Rr in Ls:                                 # column j of R is row j of the Krylov matrix
                        direct += det([[sum(map(mul, x, c)) for c in Rr] for x in LA], p) == 0
                ok_prod &= direct == fails
            silent = 0                                           # needs both sketches deficient, by (v)
            for a in (a for a in range(len(seeds)) if rkL[a] < r):
                for b in (b for b in range(len(seeds)) if rkR[b] < r):
                    rk = rank([[sum(map(mul, x, c)) % p for c in Ls[b]] for x in LAs[a]], p)
                    silent += rkL[a] == rk and rkR[b] == rk
            e = Fraction(p ** r - 1, (p - 1) * p ** k)
            ok_fail &= Fraction(fails, total) <= 1 - (1 - e) ** 2
            ok_silent &= Fraction(silent, total) <= e * e
            print("     %-55s %d   %-7d  %-20d  %-7d  %.4f, %.5f" % (name, k, fails, fails - silent, silent, 1 - (1 - e) ** 2, e * e))
    check(ok_prod, "the failures counted pair by pair agree with (iv)")
    check(ok_fail, "(iv) an attempt fails with probability at most 1 - (1 - e)^2, e = (q^r - 1) q^-k/(q - 1): below 2 q^(r-k)/(q - 1)")
    check(ok_silent, "(v) it fails and passes the check with probability at most e^2: below q^(2(r-k))/(q - 1)^2")

    # (c) F_2 itself, no extension field: more rows than the rank
    p, n, r = 2, 8, 3
    g = next(g for g in (list(low) + [1] for low in itertools.product(range(p), repeat=n)) if g[0] and irreducible(g, p))
    seeds = list(itertools.product(range(p), repeat=n))
    A = low_rank(n, r, p)
    print("   F_2 itself, n = 8, rank 3, an irreducible modulus, every pair of seeds: the fraction of failed attempts")
    ok_over = True
    line = []
    for k in range(3, 9):
        Ls = [krylov(g, s, k, p) for s in seeds]
        good_L = sum(rank(mm(L, A, p), p) == r for L in Ls)
        good_R = sum(rank(mm(A, [list(c) for c in zip(*L)], p), p) == r for L in Ls)
        fail = 1 - Fraction(good_L * good_R, len(seeds) ** 2)
        e = Fraction(p ** r - 1, (p - 1) * p ** k)
        ok_over &= fail <= 1 - (1 - e) ** 2
        line.append("k=%d: %.4f (bound %.4f)" % (k, fail, 1 - (1 - e) ** 2))
    print("     " + ";  ".join(line[:3]))
    print("     " + ";  ".join(line[3:]))
    check(ok_over, "(iv) over F_2 with k = r + j rows the failure probability is at most 1 - (1 - (2^r - 1)/2^k)^2 < 2^(1-j)")
    k = 5
    Ls = [krylov(g, s, k, p) for s in seeds]
    LAs = [mm(L, A, p) for L in Ls]
    direct = sum(rank([[sum(map(mul, x, c)) % p for c in Rr] for x in LA], p) < r for LA in LAs for Rr in Ls)
    good_L = sum(rank(X, p) == r for X in LAs)
    good_R = sum(rank(mm(A, [list(c) for c in zip(*L)], p), p) == r for L in Ls)
    check(direct == len(seeds) ** 2 - good_L * good_R, "the same count pair by pair for k = 5 (%d pairs)" % len(seeds) ** 2)
    print()


# ------------------------------------------------------------ 6. hashing with a shift register
def part_6():
    print("6. HASHING WITH A SHIFT REGISTER  (Remark 9)")
    print("   h(M) = sum_j M_j (a_j, ..., a_(j+m-1)), a the output of a shift register with characteristic polynomial g.")
    cases = bad = 0
    for p in (2, 3, 5, 7):
        for _ in range(1250):
            n = rng.randrange(3, 9)
            m = rng.randrange(1, n + 1)
            g = [rng.randrange(p) for _ in range(n)] + [1]
            state = [rng.randrange(p) for _ in range(n)]
            length = rng.randrange(1, 60)
            msg = [rng.randrange(p) for _ in range(length)]
            a = list(state)
            while len(a) < length + m:
                a.append((-sum(g[i] * a[len(a) - n + i] for i in range(n))) % p)
            h = [sum(msg[j] * a[j + i] for j in range(length)) % p for i in range(m)]
            x = pmod(msg, g, p)
            x = x + [0] * (n - len(x))
            sketch = [sum(map(mul, row, x)) % p for row in krylov_companion(g, state, m, p)]
            cases += 1
            bad += h != sketch
    check(bad == 0, "h(M) = O_m(C_g, state) x, x the coefficients of M mod g, C_g the companion matrix: %d random cases over F_2, F_3, F_5, F_7" % cases)

    ok = ok_div = True
    cases = 0
    for p, n, m in ((2, 6, 6), (2, 7, 4), (3, 4, 3), (5, 3, 3), (7, 3, 2)):
        g = random_irreducible(n, p)
        states = list(itertools.product(range(p), repeat=n))
        for _ in range(4):
            msg = [rng.randrange(p) for _ in range(rng.randrange(n, 30))]
            x = pmod(msg, g, p)
            if not x:
                continue
            x = x + [0] * (n - len(x))
            counts = {}
            for st in states:
                hv = tuple(sum(map(mul, row, x)) % p for row in krylov_companion(g, st, m, p))
                counts[hv] = counts.get(hv, 0) + 1
            cases += 1
            ok &= len(counts) == p ** m and set(counts.values()) == {p ** (n - m)}
        msg = pmul(g, [rng.randrange(p) for _ in range(5)] + [1], p)       # a multiple of g
        x = pmod(msg, g, p)
        ok_div &= not x
    check(ok, "for a fixed irreducible g and a message not divisible by g, every hash value occurs for exactly q^(n-m) of the "
              "q^n states (%d messages, every state)" % cases)
    check(ok_div, "a message divisible by g has x = 0 and is sent to zero by every state")
    print()


# ------------------------------------------------------------ 7. a deterministic family
def geometric_seed(n, gam, p):
    """u_0, ..., u_(n-1): the coefficients of 1 / ((1 - t)(1 - gam t) ... (1 - gam^(n-1) t))."""
    u = [1] + [0] * (n - 1)
    for j in range(n):
        a = pow(gam, j, p)
        for i in range(1, n):
            u[i] = (u[i] + a * u[i - 1]) % p
    return u


def part_7():
    print("7. A DETERMINISTIC FAMILY  (Corollary 17)")
    p, n = 11, 3
    u = geometric_seed(n, primitive_root(p), p)
    ok = True
    cases = 0
    most = {1: 0, 2: 0}
    moduli = [shift(n), binomial(n, 1, p)] + [[rng.randrange(p) for _ in range(n)] + [1] for _ in range(6)]
    for g in moduli:
        for k in (1, 2):
            T = range(k * (n - 1) + 1)                      # any k(n-1) + 1 field elements; here 0, 1, ..., k(n-1)
            sketches = [krylov(g, [u[i] * pow(al, i, p) % p for i in range(n)], k, p) for al in range(p)]
            for B in all_subspaces(n, k, p):
                good = [det(mm(O, B, p), p) != 0 for O in sketches]
                cases += 1
                most[k] = max(most[k], p - sum(good))
                ok &= p - sum(good) <= k * (n - 1) and any(good[al] for al in T)
    print("   F_11, n = 3, %d moduli, every subspace: at most %d (k = 1) and %d (k = 2) of the 11 values of alpha fail."
          % (len(moduli), most[1], most[2]))
    check(ok, "(i) at most k(n-1) values fail, so any k(n-1) + 1 values contain one that is injective on the subspace (%d cases)" % cases)

    p, n, r = 13, 3, 2
    u = geometric_seed(n, primitive_root(p), p)
    d = (n - 1) * r * (r + 1) // 2
    T = list(range(d + 1))
    ok = True
    fewest = len(T) ** 2
    for trial in range(40):
        g = [rng.randrange(p) for _ in range(n)] + [1]
        g2 = [rng.randrange(p) for _ in range(n)] + [1]
        if trial % 4 == 0:
            g = g2 = shift(n)
        A = low_rank(n, rng.choice((2, 3)), p)
        lefts = [mm(krylov(g, [u[i] * pow(al, i, p) % p for i in range(n)], r, p), A, p) for al in T]
        rights = [krylov(g2, [u[i] * pow(be, i, p) % p for i in range(n)], r, p) for be in T]
        good = 0
        for LA in lefts:
            for Rr in rights:
                M = [[sum(map(mul, x, c)) for c in Rr] for x in LA]
                good += bool(M[0][0] % p and det(M, p))
        fewest = min(fewest, good)
        ok &= good >= 1
    print("   Two sides, F_13, n = 3, r = 2: a grid of %d x %d pairs (alpha, beta); the fewest good pairs in 40 cases: %d."
          % (len(T), len(T), fewest))
    check(ok, "(ii) every grid of ((n-1) r(r+1)/2 + 1)^2 pairs contains one for which the minors of orders 1, ..., r are nonzero")
    print()


# ------------------------------------------------------------ 8. a larger instance
def part_8():
    print("8. A LARGER INSTANCE  (Corollary 15 with n = 2048)")
    p, n, r = 13, 2048, 12
    f = 2                                                # a non-square modulo 13; t^2048 - 2 is irreducible (Corollary 14)
    trials = 30

    def sketch_rows(k):
        s = [rng.randrange(p) for _ in range(n)]
        rows, row = [], s
        for _ in range(k):
            rows.append(row)
            row = [row[-1] * f % p] + row[:-1]           # multiplication by t modulo t^n - f
        return rows

    print("   F_13, modulus t^2048 - 2, random matrices of rank %d given as products; %d trials for each k." % (r, trials))
    ok = True
    for k in (r, r + 3):
        found = 0
        for _ in range(trials):
            Bc = [[rng.randrange(p) for _ in range(n)] for _ in range(r)]      # the columns of the left factor
            C = [[rng.randrange(p) for _ in range(n)] for _ in range(r)]       # the rows of the right factor
            LB = [[sum(map(mul, row, col)) % p for col in Bc] for row in sketch_rows(k)]
            CR = [[sum(map(mul, c, col)) % p for col in sketch_rows(k)] for c in C]
            found += rank(mm(LB, CR, p), p) == r
        e = Fraction(p ** r - 1, (p - 1) * p ** k)
        bound = float(1 - (1 - e) ** 2)
        ok &= at_most(trials - found, trials, bound)
        print("     k = %2d rows and columns: the rank was found in %d of %d trials (guarantee: more than %.5f)"
              % (k, found, trials, 1 - bound))
    check(ok, "the observed failures are within the bound 1 - (1 - e)^2 of Corollary 15 (iv)")
    print()


for part in (part_1, part_2, part_3, part_4, part_5, part_6, part_7, part_8):
    part()
print("%d checks" % CHECKS)
if FAILED:
    print("RESULT: %d CHECKS FAILED" % FAILED)
    sys.exit(1)
print("RESULT: every check of the version 5 additions passed")
