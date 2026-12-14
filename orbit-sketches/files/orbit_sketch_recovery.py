#!/usr/bin/env python3
"""
orbit_sketch_recovery.py -- checks of Corollaries 14 and 15 and of Theorem 16.

Plain Python 3, no packages.  The Krylov matrix O_k(Z, s), here called the orbit sketch, has rows
s, sZ, ..., sZ^(k-1).  For Z the transpose of the companion matrix of a monic g, row j holds the
coefficients of t^j h mod g, where h is the polynomial with coefficient vector s.  The numbers of
the results are those of version 4 of Orbit_sketch_proof.pdf.

  1. WHICH f?  (Corollary 14)  The f-circulant matrices are the case g = t^n - f.  When t^n - f is
     irreducible the counting bounds of Theorem 8 apply; the plain circulant, f = 1, never qualifies.
  2. RANK AND RECOVERY FROM TWO SKETCHES  (Corollary 15)  A matrix A of rank r is rebuilt exactly as
     (AR)(LAR)^-1(LA) from two sketches, with probability above 1 - 2/(q-1) for each attempt.
  3. SEEDS ON A CURVE  (Theorem 16)  One random field element alpha in place of n: the seed
     (u_0, u_1 alpha, ..., u_(n-1) alpha^(n-1)) fails for at most k(n-1) values of alpha.

Small cases are enumerated in full.  Larger cases are sampled, and a sampled check passes when the
observed count is within six standard deviations of the stated value or bound.

    python3 orbit_sketch_recovery.py            fixed random cases
    python3 orbit_sketch_recovery.py 12345      other random cases
"""
import sys, random, itertools
from math import sqrt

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
    return [[sum(x * y for x, y in zip(r, c)) % p for c in Bt] for r in A]


def det(M, p):
    M = [r[:] for r in M]
    n, d = len(M), 1
    for i in range(n):
        piv = next((r for r in range(i, n) if M[r][i]), None)
        if piv is None:
            return 0
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
            d = -d
        d = d * M[i][i] % p
        inv = pow(M[i][i], p - 2, p)
        for r in range(i + 1, n):
            c = M[r][i] * inv % p
            if c:
                M[r] = [(a - c * b) % p for a, b in zip(M[r], M[i])]
    return d % p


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


def low_rank(n, r, p):
    while True:
        B = [[rng.randrange(p) for _ in range(r)] for _ in range(n)]
        C = [[rng.randrange(p) for _ in range(n)] for _ in range(r)]
        A = mm(B, C, p)
        if rank(A, p) == r:
            return A


def krylov(g, s, rows, p):
    """Rows t^j h mod g for j < rows; g is monic, lowest coefficient first; h has coefficient vector s."""
    n = len(g) - 1
    out, row = [], list(s)
    for _ in range(rows):
        out.append(row)
        top = row[-1]
        row = [(-top * g[0]) % p] + [(row[i - 1] - top * g[i]) % p for i in range(1, n)]
    return out


def binomial(n, f, p):                   # t^n - f
    return [(-f) % p] + [0] * (n - 1) + [1]


# ------------------------------------------------------------ polynomials over a prime field
def trim(a):
    while a and a[-1] == 0:
        a = a[:-1]
    return a


def pmod(a, g, p):
    a = a[:]
    n = len(g) - 1
    for i in range(len(a) - 1, n - 1, -1):
        c = a[i]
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
    a, b = trim(a[:]), trim(b[:])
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


def criterion(n, f, p):                  # the classical criterion for t^n - f to be irreducible over F_p
    e = order(f, p)
    return all(e % l == 0 and ((p - 1) // e) % l != 0 for l in prime_factors(n)) and (n % 4 != 0 or p % 4 == 1)


def primitive_root(p):
    return next(g for g in range(2, p) if order(g, p) == p - 1)


# ------------------------------------------------------------ 1. which f?
def part_1():
    print("1. WHICH f?  f-CIRCULANT MATRICES WITH A COUNTING BOUND  (Corollary 14)")
    print("   The f-circulant matrix with first column s is the transpose of O_n(Z, s) for g = t^n - f.")
    tot = bad = 0
    for p in (3, 5, 7, 11, 13, 17, 29, 73):
        for n in (2, 3, 4, 5, 6, 8, 9, 12, 16, 18, 24):
            for f in range(1, p):
                tot += 1
                bad += irreducible(binomial(n, f, p), p) != criterion(n, f, p)
    check(bad == 0, "the criterion for t^n - f to be irreducible agrees with a direct test in %d cases" % tot)

    p, n, r = 5, 4, 2
    total = p ** (2 * n)
    seeds = list(itertools.product(range(p), repeat=n))
    lam = [1, 2]                                          # two eigenvalues of the circulant: lam^4 = 1 in F_5
    U = [[pow(l, j, p) for l in lam] for j in range(n)]   # eigenvectors (1, lam, lam^2, lam^3) as columns
    A_bad = mm(U, list(zip(*U)), p)
    inputs = [("an input built from two eigenvectors of the circulant", A_bad)] + \
             [("a random matrix of rank 2", low_rank(n, r, p)) for _ in range(2)]
    print("   Every pair of seeds, F_5, n = 4: the minor of order 2 of O(Z,s) A O(Z,s')^T is nonzero for")
    for label, A in inputs:
        row = []
        for f in (2, 1):
            g = binomial(n, f, p)
            left = [mm(krylov(g, s, r, p), A, p) for s in seeds]
            right = [krylov(g, s, r, p) for s in seeds]       # rows of O_2(Z, s'), the columns of its transpose
            good = 0
            for LA in left:
                for R in right:
                    a = sum(x * y for x, y in zip(LA[0], R[0]))
                    b = sum(x * y for x, y in zip(LA[0], R[1]))
                    c = sum(x * y for x, y in zip(LA[1], R[0]))
                    d = sum(x * y for x, y in zip(LA[1], R[1]))
                    good += (a * d - b * c) % p != 0
            row.append(good)
        print("      %-56s t^4 - 2: %6d   t^4 - 1: %6d   of %d" % (label, row[0], row[1], total))
        check((p - 1) * (total - row[0]) < 2 * total, "%s: t^4 - 2 fails for fewer than 2/(q-1) of the pairs (Theorem 8)" % label)
        if A is A_bad:
            check(row[1] == (p ** n * (p - 1) ** 2 // p ** 2) ** 2,
                  "the circulant succeeds on it for exactly (1 - 1/q)^4 of the pairs: %d" % row[1])
    check(irreducible(binomial(4, 2, 5), 5) and not irreducible(binomial(4, 1, 5), 5), "t^4 - 2 is irreducible over F_5 and t^4 - 1 is not")

    p, n, r, T = 5, 16, 4, 1500
    U = [[pow(l, j, p) for l in (1, 2, 3, 4)] for j in range(n)]
    A_bad = mm(U, list(zip(*U)), p)
    res = {}
    for f in (2, 1):
        g, ok = binomial(n, f, p), 0
        for _ in range(T):
            L = krylov(g, [rng.randrange(p) for _ in range(n)], r, p)
            R = list(zip(*krylov(g, [rng.randrange(p) for _ in range(n)], r, p)))
            ok += det(mm(mm(L, A_bad, p), R, p), p) != 0
        res[f] = ok
    print("   F_5, n = 16, an input of rank 4 built from eigenvectors of the circulant, %d pairs of seeds:" % T)
    print("      t^16 - 2 (irreducible):  minor nonzero in %4d   guaranteed above %.3f" % (res[2], 1 - 2 * (1 - p ** -r) / (p - 1)))
    print("      t^16 - 1 (circulant):    minor nonzero in %4d   exact rate (1 - 1/q)^8 = %.3f" % (res[1], (1 - 1 / p) ** 8))
    check(irreducible(binomial(16, 2, 5), 5), "t^16 - 2 is irreducible over F_5")
    check(at_most(T - res[2], T, 2 * (1 - p ** -r) / (p - 1)), "t^16 - 2: failures within the bound of Theorem 8 for one minor")
    check(abs(res[1] - T * (1 - 1 / p) ** 8) <= 6 * sqrt(T * 0.168 * 0.832), "t^16 - 1: successes match (1 - 1/q)^8")

    p, n, r, T = 73, 24, 16, 120
    g = binomial(n, 5, p)
    ok = 0
    for _ in range(T):
        A = low_rank(n, r, p)
        L = krylov(g, [rng.randrange(p) for _ in range(n)], r, p)
        R = list(zip(*krylov(g, [rng.randrange(p) for _ in range(n)], r, p)))
        M = mm(mm(L, A, p), R, p)
        ok += all(det([row[:i] for row in M[:i]], p) for i in range(1, r + 1))
    print("   F_73, n = 24, random matrices of rank 16, modulus t^24 - 5: all leading minors nonzero in %d of %d" % (ok, T))
    check(irreducible(g, p), "t^24 - 5 is irreducible over F_73")
    check(at_most(T - ok, T, 2 * r / (p - 1)), "failures within 2r/(q-1) = %.3f (the bound r(r+1)/q of 1991 exceeds 1 here)" % (2 * r / (p - 1)))
    print()


# ------------------------------------------------------------ 2. rank and recovery from two sketches
def rebuild(A, L, R, p):
    """From the sketches LA and AR alone: the rank of L A R and the matrix (A R_J)(L_I A R_J)^-1 (L_I A)."""
    LA, AR = mm(L, A, p), mm(A, R, p)
    core = mm(LA, R, p)
    rk = rank(core, p)
    if rk == 0:
        return 0, [[0] * len(A) for _ in A]
    I = next(c for c in itertools.combinations(range(len(core)), rk) if rank([core[i] for i in c], p) == rk)
    sub = [core[i] for i in I]
    J = next(c for c in itertools.combinations(range(len(core[0])), rk) if det([[row[j] for j in c] for row in sub], p))
    mid = inverse([[row[j] for j in J] for row in sub], p)
    return rk, mm(mm([[row[j] for j in J] for row in AR], mid, p), [LA[i] for i in I], p)


def part_2():
    print("2. RANK AND EXACT RECOVERY FROM TWO SKETCHES  (Corollary 15)")
    print("   L = O_k(Z, s) and R = O_k(Z, s')^T.  The sketches LA and AR hold 2kn numbers.")
    p, n, k = 5, 4, 2
    g = binomial(n, 2, p)
    seeds = list(itertools.product(range(p), repeat=n))
    Ls = [krylov(g, s, k, p) for s in seeds]
    Rs = [list(zip(*L)) for L in Ls]
    total = len(seeds) ** 2
    for r in (1, 2):
        A = low_rank(n, r, p)
        over = found = wrong = 0
        for L in Ls:
            LA = mm(L, A, p)
            for R in Rs:
                rk = rank(mm(LA, R, p), p)
                over += rk > r
                found += rk == r
        for L in rng.sample(Ls, 25):
            for R in rng.sample(Rs, 25):
                rk, B = rebuild(A, L, R, p)
                wrong += (rk == r) != (B == A)
        print("   F_5, n = 4, k = 2, rank %d, every pair of seeds: rank found for %d of %d" % (r, found, total))
        check(over == 0, "rank %d: the rank of LAR never exceeds the rank of A" % r)
        check((p - 1) * (total - found) < 2 * total, "rank %d: found for more than 1 - 2/(q-1) of the pairs" % r)
        check(wrong == 0, "rank %d: the rebuilt matrix equals A exactly when the rank is found (625 pairs)" % r)

    p, n, k, T, t = 7, 54, 10, 150, 6
    g = binomial(n, 3, p)
    check(irreducible(g, p), "t^54 - 3 is irreducible over F_7")
    one = rep = exact = big = 0
    for _ in range(T):
        A = low_rank(n, k, p)
        best = 0
        for a in range(t):
            L = krylov(g, [rng.randrange(p) for _ in range(n)], k, p)
            R = list(zip(*krylov(g, [rng.randrange(p) for _ in range(n)], k, p)))
            rk = rank(mm(mm(L, A, p), R, p), p)
            if a == 0:
                one += rk == k
                if rk == k:
                    exact += rebuild(A, L, R, p)[1] == A
            best = max(best, rk)
        rep += best == k
    for _ in range(40):
        A = low_rank(n, 2 * k, p)
        L = krylov(g, [rng.randrange(p) for _ in range(n)], k, p)
        R = list(zip(*krylov(g, [rng.randrange(p) for _ in range(n)], k, p)))
        big += rank(mm(mm(L, A, p), R, p), p) == k
    print("   F_7, n = 54, rank 10, k = 10, modulus t^54 - 3, %d matrices:" % T)
    print("      one attempt:   rank found for %3d   (the failure rate is proved to be below %.3f)" % (one, 2 / (p - 1)))
    print("      six attempts:  rank found for %3d   (the failure rate is proved to be below %.4f)" % (rep, (2 / (p - 1)) ** t))
    print("      a 54 x 54 matrix of rank 10 is stored as 2 x 10 x 54 = 1080 numbers in place of 2916")
    check(at_most(T - one, T, 2 / (p - 1)), "one attempt: failures within 2/(q-1)")
    check(at_most(T - rep, T, (2 / (p - 1)) ** t), "the largest rank of six attempts: failures within (2/(q-1))^6")
    check(exact == one, "every matrix whose rank was found at the first attempt was rebuilt exactly (%d)" % one)
    check(at_most(40 - big, 40, 2 / (p - 1)), "rank 20 > k: the sketch reports k, so a larger k is known to be needed (%d of 40)" % big)

    # a matrix over F_2, handled in F_4 = {0, 1, w, w+1}: the bound 2/(q-1) is 2/3 there, and of no use over F_2
    MUL = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    INV = [0, 1, 3, 2]

    def dot4(u, v):
        x = 0
        for a, b in zip(u, v):
            x ^= MUL[a][b]
        return x

    def mm4(A, B):
        Bt = list(zip(*B))
        return [[dot4(r, c) for c in Bt] for r in A]

    def rank4(M):
        M = [list(r) for r in M]
        rk = 0
        for c in range(len(M[0])):
            piv = next((i for i in range(rk, len(M)) if M[i][c]), None)
            if piv is None:
                continue
            M[rk], M[piv] = M[piv], M[rk]
            inv = INV[M[rk][c]]
            for i in range(len(M)):
                if i != rk and M[i][c]:
                    k4 = MUL[M[i][c]][inv]
                    M[i] = [a ^ MUL[k4][b] for a, b in zip(M[i], M[rk])]
            rk += 1
        return rk

    def krylov4(s, rows):                 # modulus t^3 + w, irreducible over F_4: every nonzero cube is 1
        out, row = [], list(s)
        for _ in range(rows):
            out.append(row)
            row = [MUL[2][row[2]], row[0], row[1]]
        return out

    n = 3
    seeds = list(itertools.product(range(4), repeat=n))
    Ls = [krylov4(s, n) for s in seeds]
    worst = 1.0
    mats = [M for M in ([[(bits >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)] for bits in range(1, 512))]
    over = cases = 0
    for A in rng.sample(mats, 40):
        r = rank4(A)
        found = 0
        for L in Ls:
            LA = mm4(L[:r], A)
            for L2 in Ls:
                rk = rank4(mm4(LA, list(zip(*L2[:r]))))
                over += rk > r
                found += rk == r
        cases += 1
        worst = min(worst, found / 4096)
    print("   Matrices over F_2 handled in F_4, n = 3, modulus t^3 + w, every pair of seeds, %d matrices:" % cases)
    print("      smallest fraction of pairs that find the rank: %.3f   (guaranteed above 1/3)" % worst)
    check(over == 0 and worst > 1 / 3, "over F_4 the rank is found for more than 1 - 2/(q-1) = 1/3 of the pairs, and never exceeded")
    print()


# ------------------------------------------------------------ 3. seeds on a curve
def geometric_seed(n, gam, p):
    """u_0, ..., u_(n-1): the coefficients of 1 / ((1 - t)(1 - gam t) ... (1 - gam^(n-1) t))."""
    u = [1] + [0] * (n - 1)
    for j in range(n):
        a = pow(gam, j, p)
        for i in range(1, n):
            u[i] = (u[i] + a * u[i - 1]) % p
    return u


def bad_values(g, u, B, k, p):
    """The number of nonzero alpha for which O_k(Z, (u_i alpha^i)) is not injective on the column space of B."""
    n = len(u)
    cnt = 0
    for al in range(1, p):
        c = [u[i] * pow(al, i, p) % p for i in range(n)]
        cnt += det(mm(krylov(g, c, k, p), B, p), p) == 0
    return cnt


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


def part_3():
    print("3. SEEDS ON A CURVE: ONE RANDOM FIELD ELEMENT  (Theorem 16)")
    print("   Seed (u_0, u_1 alpha, ..., u_(n-1) alpha^(n-1)), with u the coefficients of 1/((1-t)(1-gam t)...(1-gam^(n-1) t)).")
    cases = bad = 0
    for p in (11, 13, 31, 37, 61):
        gam = primitive_root(p)
        for n in range(2, min(7, (p - 1) // 2) + 1):       # the order p - 1 of gam must be at least 2n - 1
            u = geometric_seed(n, gam, p)
            for k in range(1, n + 1):
                for I in itertools.combinations(range(n), k):
                    cases += 1
                    bad += det([[u[l - j] if l >= j else 0 for l in I] for j in range(k)], p) == 0
    check(bad == 0, "Lemma: every maximal minor of the Toeplitz matrix of u is nonzero (%d minors)" % cases)
    p, n = 11, 6                                          # the order of gam is 10, below 2n - 1 = 11
    u = geometric_seed(n, primitive_root(p), p)
    zero = sum(det([[u[l - j] if l >= j else 0 for l in I] for j in range(k)], p) == 0
               for k in range(1, n + 1) for I in itertools.combinations(range(n), k))
    check(zero > 0, "the condition on the order of gam is needed: over F_11 with n = 6, %d minors vanish" % zero)

    p, n = 11, 3
    u = geometric_seed(n, primitive_root(p), p)
    gs = [[0] * n + [1], binomial(n, 1, p), binomial(n, 2, p)] + [[rng.randrange(p) for _ in range(n)] + [1] for _ in range(22)]
    cases = over = 0
    worst = {}
    for g in gs:
        for k in range(1, n + 1):
            for B in all_subspaces(n, k, p):
                c = bad_values(g, u, B, k, p)
                cases += 1
                over += c > k * (n - 1)
                worst[k] = max(worst.get(k, 0), c)
    print("   F_11, n = 3, %d moduli, every subspace: largest number of bad alpha for k = 1, 2, 3: %d, %d, %d  (bounds 2, 4, 6)"
          % (len(gs), worst[1], worst[2], worst[3]))
    check(over == 0, "at most k(n-1) nonzero values of alpha fail, for every subspace (%d cases)" % cases)

    cases = over = 0
    for p, n in ((31, 4), (31, 5), (37, 6), (61, 5)):
        u = geometric_seed(n, primitive_root(p), p)
        for g in [[0] * n + [1], binomial(n, 1, p)] + [[rng.randrange(p) for _ in range(n)] + [1] for _ in range(4)]:
            for k in range(1, n + 1):
                Bs = [[[int(x == I[b]) for b in range(k)] for x in range(n)] for I in itertools.combinations(range(n), k)]
                while len(Bs) < 30:
                    B = [[rng.randrange(p) for _ in range(k)] for _ in range(n)]
                    if rank(B, p) == k:
                        Bs.append(B)
                for B in Bs[:30]:
                    cases += 1
                    over += bad_values(g, u, B, k, p) > k * (n - 1)
    check(over == 0, "the same over F_31, F_37 and F_61 with n up to 6, coordinate and random subspaces (%d cases)" % cases)

    p, n, k = 31, 4, 2
    B = [[int(x == (1, 2)[b]) for b in range(k)] for x in range(n)]
    c = bad_values([0] * n + [1], [1] * n, B, k, p)
    check(c == p - 1, "the choice of u matters: u = (1,...,1) with g = t^4 fails on a coordinate plane for all %d values" % c)

    worst = 0
    p, n, r = 31, 4, 2
    u = geometric_seed(n, primitive_root(p), p)
    for _ in range(5):
        g = [rng.randrange(p) for _ in range(n)] + [1]
        g2 = [rng.randrange(p) for _ in range(n)] + [1]
        A = low_rank(n, r, p)
        rights = [list(zip(*krylov(g2, [u[i] * pow(be, i, p) % p for i in range(n)], r, p))) for be in range(1, p)]
        badp = 0
        for al in range(1, p):
            LA = mm(krylov(g, [u[i] * pow(al, i, p) % p for i in range(n)], r, p), A, p)
            for R in rights:
                M = mm(LA, R, p)
                badp += not (M[0][0] and det(M, p))
        worst = max(worst, badp)
    bound = r * (r + 1) * (n - 1) * (p - 1)
    print("   Two sides, two random elements, F_31, n = 4, rank 2: at most %d of %d pairs (alpha, beta) fail; bound %d"
          % (worst, (p - 1) ** 2, bound))
    check(worst <= bound, "two-sided: the leading minors of orders 1 and 2 fail for at most r(r+1)(n-1)|S| pairs")
    print()


for part in (part_1, part_2, part_3):
    part()
print("%d checks" % CHECKS)
if FAILED:
    print("RESULT: %d CHECKS FAILED" % FAILED)
    sys.exit(1)
print("RESULT: every recovery check passed")
