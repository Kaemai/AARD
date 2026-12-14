#!/usr/bin/env python3
"""Evaluating the application of Section 13: exact predictions, and multipliers measured side by side.

Plain Python 3, no packages.  About a minute; with the word "full", larger cases and more draws (about eight
minutes).  A word such as "part4" runs that part alone, and a number sets the seed of the random choices.

    python3 orbit_sketch_benchmark.py            python3 orbit_sketch_benchmark.py full
    python3 orbit_sketch_benchmark.py matrix=FILE p=3 draws=300          (a matrix of your own, see the end)

THE TASK.  A is an n x n matrix over F_p, given as a black box v -> A v, and b lies in its column space.  Find x
with A x = b.  Algorithm S draws a random MULTIPLIER P, runs Wiedemann's method on B = A P, and discards P when a
minimal polynomial with zero constant term appears.  Everything here is about one question: how good is a family
of multipliers?  The paper's multiplier is M_h, multiplication by a random element h of the field with p^n
elements.

THE FIGURE OF MERIT.  For a multiplier P the solver answers exactly when b lies in the column space of B^n
(Proposition 33).  For a uniform right-hand side in the column space of A that has probability
p^(rank(B^n) - rank(A)).  Its mean over P is the ANSWER PROBABILITY of the family on A: the chance that one
multiplier leads to an answer for a random right-hand side.  It is computed from ranks alone, so it does not
depend on how the solver is programmed.  The cruder event "B has a nilpotent Jordan block of size above 1, or a
smaller rank than A" is called a FAILURE; Corollary 24 bounds the probability of failure, and without a failure
the solver answers every right-hand side in the column space.

WHAT IS COMPARED.  Seven families of multipliers, all defined in this file, under one solver and one cost model
(products by A): none; a random diagonal matrix; a random sparse matrix; a random unit triangular Toeplitz matrix
(multiplication modulo t^n, "shift"); a random invertible circulant (modulo t^n - 1); M_h (modulo an irreducible
polynomial, "field"); and a uniform invertible matrix ("dense").  No figure in the output is taken from another
paper.

THE PARTS.
  1. Every pair of subspaces, exactly (Theorem 23, Proposition 34): the true worst case of the field multiplier.
  2. When the solver answers (Proposition 33): every multiplier and every right-hand side of small matrices.
  3. Multipliers that fail on some matrix for every choice (Proposition 35): every unit of reducible moduli.
  4. The seven families on ten matrices: answer probabilities, with the exact predictions tested.
  5. Algorithm S end to end with each family, with every product by A counted.
  6. The sampler, the rank and the certificate for an inconsistent system (Theorem 26, Proposition 36).
  7. A published preconditioner, that of Mulders (2000), as an eighth family: his lemmas, the ten matrices of
     part 4, and the matrix built against the field multiplier over F_2.

A MATRIX OF YOUR OWN.  With matrix=FILE the seven families are run on the square matrix in that file (one row on
each line, entries separated by spaces or commas, reduced modulo the prime given as p=, which is 2 if it is left
out; draws= sets the number of multipliers drawn for each family).  The predictions for the field multiplier and
for the dense one are tested on it in the same way as in part 4.  The time grows like n^3 for each draw.

A sampled prediction counts as refuted when the exact binomial tail of what was observed is below one in a
million; otherwise the line says "consistent".  Exact statements are compared exactly.
"""
import itertools
import math
import random
import struct
import sys
from fractions import Fraction

ARGS = sys.argv[1:]
FULL = "full" in ARGS
SEED = int(next((a for a in ARGS if a.isdigit()), 2026))
ONLY = [int(a[4:]) for a in ARGS if a.startswith("part") and a[4:].isdigit()]
CHECKS = FAILED = 0
LEVEL = 1e-6


def check(condition, text):
    global CHECKS, FAILED
    CHECKS += 1
    if not condition:
        FAILED += 1
    print("   check: %s -- %s" % (text, "ok" if condition else "FAILED"))


# ---------------------------------------------------------------- exact binomial tails for the sampled predictions
def log_pmf(k, trials, prob):
    return (math.lgamma(trials + 1) - math.lgamma(k + 1) - math.lgamma(trials - k + 1)
            + k * math.log(prob) + (trials - k) * math.log(1 - prob))


def tail_ge(k, trials, prob):
    """P(X >= k) for X binomial."""
    if k <= 0:
        return 1.0
    if prob <= 0:
        return 0.0
    if prob >= 1:
        return 1.0
    return min(1.0, sum(math.exp(log_pmf(i, trials, prob)) for i in range(k, trials + 1)))


def tail_le(k, trials, prob):
    if k >= trials:
        return 1.0
    if prob >= 1:
        return 0.0
    if prob <= 0:
        return 1.0
    return min(1.0, sum(math.exp(log_pmf(i, trials, prob)) for i in range(0, k + 1)))


def at_most(k, trials, prob):
    """Is 'the probability is at most prob' consistent with k events in the given number of trials?"""
    return tail_ge(k, trials, float(prob)) >= LEVEL


def equal_to(k, trials, prob):
    """Is 'the probability is exactly prob' consistent with k events in the given number of trials?"""
    return min(tail_ge(k, trials, float(prob)), tail_le(k, trials, float(prob))) >= LEVEL / 2


# ---------------------------------------------------------------- the constants of Section 13
def bound(q, a, b):
    """Theorem 23 as a proportion: at most this share of the multipliers fails for dimensions a and b."""
    return Fraction((q ** a - 1) * (q ** b - 1), (q - 1) * (q ** (a + b) - 1))


def kappa(q, n, r):
    """Proposition 25: the share of the pairs of subspaces of dimensions r and n - r that meet."""
    num = den = Fraction(1)
    for j in range(1, r + 1):
        num *= 1 - Fraction(1, q ** j)
    for j in range(n - r + 1, n + 1):
        den *= 1 - Fraction(1, q ** j)
    return 1 - num / den


def phi(q):
    x = 1.0
    for j in range(1, 200):
        x *= 1 - float(q) ** -j
    return x


# ---------------------------------------------------------------- arithmetic modulo a prime p: dense matrices
def rank(M, p):
    M = [r[:] for r in M]
    rk, rows, cols = 0, len(M), (len(M[0]) if M else 0)
    for c in range(cols):
        piv = next((r for r in range(rk, rows) if M[r][c]), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        pr = M[rk]
        iv = pow(pr[c], -1, p)
        for r in range(rk + 1, rows):
            x = M[r][c]
            if x:
                f = x * iv % p
                M[r] = [(a - f * b) % p for a, b in zip(M[r], pr)]
        rk += 1
        if rk == rows:
            break
    return rk


def matmul(A, B, p):
    Bt = list(zip(*B))
    return [[sum(map(int.__mul__, row, col)) % p for col in Bt] for row in A]


def matvec(A, v, p):
    return [sum(map(int.__mul__, row, v)) % p for row in A]


def transpose(A):
    return [list(r) for r in zip(*A)]


def kernel(M, p):
    """A basis of the vectors x with M x = 0."""
    M = [r[:] for r in M]
    rows, cols = len(M), len(M[0])
    piv, rk = [], 0
    for c in range(cols):
        pr = next((r for r in range(rk, rows) if M[r][c]), None)
        if pr is None:
            continue
        M[rk], M[pr] = M[pr], M[rk]
        iv = pow(M[rk][c], -1, p)
        M[rk] = [x * iv % p for x in M[rk]]
        for r in range(rows):
            if r != rk and M[r][c]:
                f = M[r][c]
                M[r] = [(a - f * b) % p for a, b in zip(M[r], M[rk])]
        piv.append(c)
        rk += 1
    basis = []
    for fc in (c for c in range(cols) if c not in piv):
        v = [0] * cols
        v[fc] = 1
        for r, pc in enumerate(piv):
            v[pc] = (-M[r][fc]) % p
        basis.append(v)
    return basis


def inverse(M, p):
    n = len(M)
    W = [row[:] + [int(i == j) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        piv = next(r for r in range(c, n) if W[r][c])
        W[c], W[piv] = W[piv], W[c]
        iv = pow(W[c][c], -1, p)
        W[c] = [x * iv % p for x in W[c]]
        for r in range(n):
            if r != c and W[r][c]:
                f = W[r][c]
                W[r] = [(a - f * b) % p for a, b in zip(W[r], W[c])]
    return [row[n:] for row in W]


def stable_rank(B, p, known=None):
    """The rank of B^n, by repeated squaring until the rank stops falling."""
    r = rank(B, p) if known is None else known
    P = B
    while r:
        P = matmul(P, P, p)
        r2 = rank(P, p)
        if r2 == r:
            break
        r = r2
    return r


def random_invertible(n, p, rnd):
    while True:
        P = [[rnd.randrange(p) for _ in range(n)] for _ in range(n)]
        if rank(P, p) == n:
            return P


def random_of_rank(n, r, p, rnd):
    while True:
        X = [[rnd.randrange(p) for _ in range(r)] for _ in range(n)]
        Y = [[rnd.randrange(p) for _ in range(n)] for _ in range(r)]
        A = matmul(X, Y, p)
        if rank(A, p) == r:
            return A


def matrix_with(C, N, p, rnd=None):
    """A matrix whose column space is spanned by the vectors C and whose null space by the vectors N
    (len(C) + len(N) = n).  With rnd, the isomorphism between the two is random."""
    n, r = len(C[0]), len(C)
    Y = kernel(N, p)                                   # r functionals that vanish on N
    assert len(Y) == r and len(N) == n - r
    X = transpose(C)                                   # n x r
    if rnd is not None:
        X = matmul(X, random_invertible(r, p, rnd), p)
    return matmul(X, Y, p)


# ---------------------------------------------------------------- polynomials over F_p, coefficient lists (low first)
def ptrim(a):
    while a and a[-1] == 0:
        a = a[:-1]
    return a


def pmod(a, g, p):
    a, n = a[:], len(g) - 1
    iv = pow(g[n], -1, p)
    for d in range(len(a) - 1, n - 1, -1):
        c = a[d] * iv % p
        if c:
            for i in range(n + 1):
                a[d - n + i] = (a[d - n + i] - c * g[i]) % p
    return a[:n]


def pmulmod(a, b, g, p):
    """a b mod g for g monic of degree n; a, b of length n."""
    n = len(g) - 1
    res = [0] * (2 * n - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    res[i + j] += x * y
    res = [x % p for x in res]
    for d in range(2 * n - 2, n - 1, -1):
        c = res[d]
        if c:
            for i in range(n):
                if g[i]:
                    res[d - n + i] = (res[d - n + i] - c * g[i]) % p
    return res[:n]


def ppowmod(a, e, g, p):
    n = len(g) - 1
    result = [1] + [0] * (n - 1)
    while e:
        if e & 1:
            result = pmulmod(result, a, g, p)
        a = pmulmod(a, a, g, p)
        e >>= 1
    return result


def pgcd(a, b, p):
    a, b = ptrim(a[:]), ptrim(b[:])
    while b:
        if len(a) < len(b):
            a, b = b, a
            continue
        a, b = b, ptrim(pmod(a, b, p))
    return a


def prime_factors(m):
    out, d = [], 2
    while d * d <= m:
        if m % d == 0:
            out.append(d)
            while m % d == 0:
                m //= d
        d += 1
    return out + ([m] if m > 1 else [])


def is_irreducible(g, p):
    """Rabin's test for a monic g of degree n over F_p: x^(p^n) = x modulo g, and x^(p^(n/r)) - x is coprime to g
    for every prime r dividing n."""
    n = len(g) - 1
    if n == 1:
        return True
    x = [0, 1] + [0] * (n - 2)
    frob = [x]                                         # frob[i] = x^(p^i) mod g
    for _ in range(n):
        frob.append(ppowmod(frob[-1], p, g, p))
    if frob[n] != x:
        return False
    for r in prime_factors(n):
        d = [(u - v) % p for u, v in zip(frob[n // r], x)]
        if len(ptrim(pgcd(g, d, p))) != 1:
            return False
    return True


def irreducible(n, p):
    """A monic irreducible polynomial of degree n over F_p: the first binomial, trinomial or polynomial with five
    terms that passes Rabin's test, in a fixed order; if there is none, the first one in a fixed pseudo-random
    sequence."""
    for a in range(1, p):
        g = [(-a) % p] + [0] * (n - 1) + [1]
        if is_irreducible(g, p):
            return g
    for k in range(1, n):
        for a in range(1, p):
            for b in range(1, p):
                g = [b] + [0] * (n - 1) + [1]
                g[k] = a
                if is_irreducible(g, p):
                    return g
    for k in range(3, n):                              # three middle terms: needed over F_2 when 8 divides n
        for j in range(2, k):
            for i in range(1, j):
                g = [1] + [0] * (n - 1) + [1]
                g[k] = g[j] = g[i] = 1
                if is_irreducible(g, p):
                    return g
    rnd = random.Random(1000003 * n + p)
    while True:
        g = [rnd.randrange(p) for _ in range(n)] + [1]
        if g[0] and is_irreducible(g, p):
            return g


def mult_matrix(h, g, p):
    """The matrix of v -> h v on F_p[t]/(g) in the basis 1, t, ..., t^(n-1): column j holds t^j h mod g."""
    n = len(g) - 1
    cols, v = [], list(h)
    for _ in range(n):
        cols.append(v)
        w = [0] + v                                    # times t
        c = w[n]
        v = [(w[i] - c * g[i]) % p for i in range(n)]
    return transpose(cols)


# ====================================================================================================== part 1
def primitive_polynomial(n, p):
    """The first monic polynomial of degree n, in a fixed order, modulo which t has order p^n - 1."""
    one, t = [1] + [0] * (n - 1), [0, 1] + [0] * (n - 2)
    for coeffs in itertools.product(range(p), repeat=n):
        g = list(coeffs) + [1]
        if g[0] == 0:
            continue
        x, e = t[:], 1
        while x != one and e < p ** n:
            x = pmulmod(x, t, g, p)
            e += 1
        if e == p ** n - 1:
            return g
    raise ValueError


def log_table(n, p):
    """K = F_p[t]/(g) with t a generator: the logarithm of every nonzero element, coded as an integer in base p."""
    g = primitive_polynomial(n, p)
    log, x, t = {}, [1] + [0] * (n - 1), [0, 1] + [0] * (n - 2)
    for i in range(p ** n - 1):
        log[sum(c * p ** k for k, c in enumerate(x))] = i
        x = pmulmod(x, t, g, p)
    return g, log


def subspaces(n, k, p):
    """Every subspace of dimension k of F_p^n once, as the rows of its reduced echelon form."""
    for pivots in itertools.combinations(range(n), k):
        free = [(r, c) for r in range(k) for c in range(pivots[r] + 1, n) if c not in pivots]
        for vals in itertools.product(range(p), repeat=len(free)):
            rows = [[0] * n for _ in range(k)]
            for r in range(k):
                rows[r][pivots[r]] = 1
            for (r, c), v in zip(free, vals):
                rows[r][c] = v
            yield rows


def lines_of(basis, p, log):
    """The logarithm of one generator of every line of the span of the basis."""
    n, out = len(basis[0]), []
    for coef in itertools.product(range(p), repeat=len(basis)):
        if next((c for c in coef if c), 0) != 1:       # one vector on each line: first nonzero coefficient 1
            continue
        v = [sum(c * b[i] for c, b in zip(coef, basis)) % p for i in range(n)]
        out.append(log[sum(c * p ** k for k, c in enumerate(v))])
    return out


def subspaces_with_one(n, a, p, log):
    """Every subspace of dimension a of K that contains 1.  Any subspace can be scaled to contain 1, and scaling
    C or N only permutes the multipliers, so these represent all pairs."""
    one = [1] + [0] * (n - 1)
    return [lines_of([one] + [[0] + r for r in rows], p, log) for rows in subspaces(n - 1, a - 1, p)]


def scattered_pair(n, p, g):
    """For n = 2a: C = the subfield L with p^a elements and N = {x + t x^p : x in L}, as lists of basis vectors."""
    a = n // 2
    basis = [[int(i == j) for j in range(n)] for i in range(n)]
    frob = [[(u - v) % p for u, v in zip(ppowmod(b, p ** a, g, p), b)] for b in basis]
    L = kernel(transpose(frob), p)                     # the x with x^(p^a) = x
    t = [0, 1] + [0] * (n - 2)
    N = [[(u + v) % p for u, v in zip(x, pmulmod(t, ppowmod(x, p, g, p), g, p))] for x in L]
    return L, N


def part_1():
    print("1. EVERY PAIR OF SUBSPACES, EXACTLY  (Theorem 23, Proposition 34)")
    print("   K = F_p[t]/(g).  A multiplier h FAILS on (C, N), of dimensions a and n - a, when hC meets N.  The")
    print("   number of failing h is the number of distinct quotients nu/c; every pair is taken, up to scaling.")
    cases = [(2, 4), (2, 5), (2, 6), (2, 7), (3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (7, 3)]
    cases += [(2, 8)] if FULL else []
    ok_bound = ok_low = ok_line = ok_mean = ok_scat = ok_strict = True
    rows, pairs_total = [], 0
    for p, n in cases:
        g, log = log_table(n, p)
        classes = (p ** n - 1) // (p - 1)              # multipliers up to scalars
        for a in range(1, n // 2 + 1):
            if (p, n) == (2, 8) and a > 2:
                continue                               # too many pairs for this file
            b = n - a
            Cs = subspaces_with_one(n, a, p, log)
            Ns = Cs if a == b else subspaces_with_one(n, b, p, log)
            limit = bound(p, a, b) * classes           # an integer: (p^a - 1)(p^b - 1)/(p - 1)^2
            worst = total = 0
            best = classes
            for C in Cs:
                for N in Ns:
                    f = len({(x - y) % classes for x in N for y in C})
                    worst, best, total = max(worst, f), min(best, f), total + f
            count = len(Cs) * len(Ns)
            pairs_total += count
            ok_bound &= worst <= limit
            least = (p ** b - 1) // (p - 1)            # a <= b: at least p^b - 1 multipliers fail
            ok_low &= best >= least and (n != 2 * a or best == least)
            ok_mean &= Fraction(total, count * classes) == kappa(p, n, a)
            if a == 1:
                ok_line &= worst == best == limit
            if n == 2 * a:
                ok_scat &= worst == limit
            if a >= 2 and n != 2 * a:
                ok_strict &= worst < limit
            rows.append((p, n, a, b, count, worst / classes, float(bound(p, a, b)), float(kappa(p, n, a)),
                         best / classes))
    print("     p   n   a   b     pairs   largest share   Theorem 23   mean = kappa   smallest share")
    for row in rows:
        print("    %2d  %2d  %2d  %2d  %8d      %.4f        %.4f       %.4f         %.4f" % row)
    check(ok_bound, "no pair has more failing multipliers than (p^a - 1)(p^b - 1)/(p - 1)  [%d pairs]"
          % pairs_total)
    check(ok_low, "no pair has fewer than p^b - 1, and for n = 2a some pair has exactly p^a - 1 "
                  "(Proposition 34 (i), (ii))")
    check(ok_line, "a = 1: the two ends agree, and every pair has exactly p^b - 1 (Proposition 34 (i))")
    check(ok_mean, "the mean over the pairs is kappa(p, n, a), as fractions (Proposition 34 (iv))")
    check(ok_scat, "n = 2a: the largest share over the pairs is the bound itself (Proposition 34 (ii))")
    check(ok_strict, "observed: for a >= 2 and n not 2a the largest share is below the bound, in these cases")
    # the explicit pair of Proposition 34 (ii), also in cases too large for a table of all pairs
    ok_pair = True
    for p, n in ((2, 4), (2, 6), (2, 8), (2, 10), (3, 4), (3, 6), (5, 4), (7, 2)):
        g, log = log_table(n, p)
        a = n // 2
        L, N = scattered_pair(n, p, g)
        code = lambda v: sum(c * p ** k for k, c in enumerate(v))
        span = lambda vs: [[sum(c * v[i] for c, v in zip(co, vs)) % p for i in range(n)]
                           for co in itertools.product(range(p), repeat=len(vs)) if any(co)]
        quotients = {}
        for x in span(N):
            for y in span(L):
                h = (log[code(x)] - log[code(y)]) % (p ** n - 1)
                quotients[h] = quotients.get(h, 0) + 1
        ok_pair &= len(L) == len(N) == a and len(quotients) == (p ** a - 1) ** 2 // (p - 1)
        ok_pair &= set(quotients.values()) == {p - 1}  # every nonzero intersection is a line
    check(ok_pair, "C = subfield, N = {x + t x^p}: exactly (p^a - 1)^2/(p - 1) multipliers fail, each on a line")
    # the same pair as a matrix: how much rank is lost, and the answer probability, for every multiplier
    print("   One matrix with these two spaces as column space and null space, and every multiplier h: the share")
    print("   that fails, by ranks; the multipliers by the rank that (A M_h)^n has lost; the answer probability.")
    print("     p   n   failing share   lost 0, 1, 2, ...                         answer probability   1 - p/(p^2-1)")
    series = [(2, 4), (2, 6), (2, 8), (2, 10), (2, 12), (3, 4), (3, 6), (3, 8), (5, 4), (5, 6)]
    series += [(2, 14), (3, 10)] if FULL else []
    ok_ranks = ok_floor = True
    previous = {}
    for p, n in sorted(series):
        a = n // 2
        g = irreducible(n, p)
        L, N = scattered_pair(n, p, g)
        A = matrix_with(L, N, p)
        lost = [0] * (a + 1)
        for h in itertools.product(range(p), repeat=n):
            if next((c for c in h if c), 0) == 1:      # one multiplier on each line; scalars change nothing
                lost[a - stable_rank(matmul(A, mult_matrix(list(h), g, p), p), p, a)] += 1
        count = sum(lost)
        alpha = sum(Fraction(m, p ** k) for k, m in enumerate(lost)) / count
        floor = 1 - Fraction(p, p * p - 1)
        ok_ranks &= rank(A, p) == a and Fraction(count - lost[0], count) == bound(p, a, a)
        ok_floor &= floor < alpha < previous.get(p, 1)
        previous[p] = alpha
        print("    %2d  %2d      %.4f       %-40s      %.4f            %.4f"
              % (p, n, 1 - lost[0] / count, " ".join(map(str, lost)), alpha, floor))
    check(ok_ranks, "the failing share of that matrix, counted by ranks, is the bound of Theorem 23 again")
    check(ok_floor, "observed: its answer probability falls as n grows and stays above 1 - p/(p^2 - 1), in these cases")
    print()


# ---------------------------------------------------------------- Algorithm S with an arbitrary multiplier
def berlekamp_massey(seq, p):
    """Returns (L, C) with C[0] = 1 and sum_{i=0}^{L} C[i] seq[j-i] = 0 for L <= j < len(seq), L least."""
    C, B = [1], [1]
    L, m, b = 0, 1, 1
    for j, sj in enumerate(seq):
        d = sj
        for i in range(1, min(L, len(C) - 1) + 1):
            d += C[i] * seq[j - i]
        d %= p
        if d == 0:
            m += 1
            continue
        coef = (-d * pow(b, -1, p)) % p
        T = C[:] if 2 * L <= j else None
        if len(C) < len(B) + m:
            C = C + [0] * (len(B) + m - len(C))
        for i, x in enumerate(B):
            if x:
                C[i + m] = (C[i + m] + coef * x) % p
        if T is not None:
            L, B, b, m = j + 1 - L, T, d, 1
        else:
            m += 1
    C = C + [0] * (L + 1 - len(C))
    return L, C[:L + 1]


def new_cost():
    return {"multipliers": 0, "rounds": 0, "products": 0, "most in a round": 0}


def step_2(apply_B, b, n, p, rnd, cost, max_rounds=60):
    """Step 2 of Algorithm S for one multiplier.  Keeps B y + c = b and drives c to zero with the minimal
    polynomials of the sequences u B^i c.  Returns y with B y = b, or None when a minimal polynomial with zero
    constant term appears (the multiplier is then discarded)."""
    y, c = [0] * n, b
    for _ in range(max_rounds):
        if not any(c):
            return y
        cost["rounds"] += 1
        before = cost["products"]
        u = [rnd.randrange(p) for _ in range(n)]
        seq, v = [], c
        for i in range(2 * n):
            seq.append(sum(map(int.__mul__, u, v)) % p)
            if i < 2 * n - 1:
                v = apply_B(v)
        L, C = berlekamp_massey(seq, p)
        if L and C[L] == 0:
            cost["most in a round"] = max(cost["most in a round"], cost["products"] - before)
            return None
        if L:
            iv = pow(C[L], -1, p)                      # f = 1 + f_1 z + ... + f_L z^L, the minimal polynomial
            f = [C[L - i] * iv % p for i in range(L + 1)]
            w, v = [0] * n, c
            for i in range(1, L + 1):
                if f[i]:
                    fi = f[i]
                    w = [(x + fi * z) % p for x, z in zip(w, v)]
                if i < L:
                    v = apply_B(v)
            y = [(x - z) % p for x, z in zip(y, w)]    # B y + c = b is kept:
            c = [(x + z) % p for x, z in zip(c, apply_B(w))]       # c <- f(B) c
        cost["most in a round"] = max(cost["most in a round"], cost["products"] - before)
    return y if not any(c) else None


def algorithm_S(apply_A, draw, b, n, p, rnd, cost, max_multipliers=50):
    """Solves A x = b for b in the column space of A.  draw(rnd) returns a function v -> P v.
    Returns x, or None if no multiplier among max_multipliers led to an answer."""
    for _ in range(max_multipliers):
        cost["multipliers"] += 1
        apply_P = draw(rnd)

        def apply_B(v):
            cost["products"] += 1
            return apply_A(apply_P(v))

        y = step_2(apply_B, b, n, p, rnd, cost)
        if y is not None:
            return apply_P(y)
    return None


def kronecker_multiplier(h, n, p, a):
    """v -> h v modulo t^n - a, by one multiplication of long integers (a = 0: modulo t^n; a = 1: circulant)."""
    fmt, fmt2 = "<%dI" % n, "<%dI" % (2 * n)
    assert n * (p - 1) ** 2 < 2 ** 32                  # no carry between the slots of 32 bits
    H = int.from_bytes(struct.pack(fmt, *h), "little")

    def times(v):
        prod = H * int.from_bytes(struct.pack(fmt, *v), "little")
        c = struct.unpack(fmt2, prod.to_bytes(8 * n, "little"))
        return [(c[i] + a * c[i + n]) % p for i in range(n)]
    return times


def sparse_apply(rows, p):
    """rows[i] = list of (column, value): the black box v -> A v."""
    def apply(v):
        return [sum(val * v[col] for col, val in row) % p for row in rows]
    return apply




# ====================================================================================================== part 2
def all_vectors(n, p):
    return [list(v) for v in itertools.product(range(p), repeat=n)]


def part_2():
    print("2. WHEN THE SOLVER ANSWERS  (Proposition 33)")
    print("   Every nonzero multiplier h and every right-hand side b in the column space, for small matrices:")
    print("   step 2 of Algorithm S is run on B = A M_h, and the outcome is compared with membership of b in the")
    print("   column space of B^n.")
    rnd = random.Random(SEED + 2)
    ok_iff = ok_solution = ok_prob = ok_any = True
    runs = answered = any_runs = any_singular = 0
    for p, n in ((2, 4), (2, 5), (3, 3), (3, 4), (5, 2), (5, 3)):
        g = irreducible(n, p)
        mats = [random_of_rank(n, r, p, rnd) for r in range(1, n) for _ in range(2)]
        mats.append([[int(i == j + 1) for j in range(n)] for i in range(n)])              # a nilpotent block
        mats.append([[int(i == j and i < n - 1) for j in range(n)] for i in range(n)])    # no nilpotent block
        hs = [h for h in all_vectors(n, p) if any(h)]
        for A in mats:
            r = rank(A, p)
            column_space = sorted(set(tuple(matvec(A, v, p)) for v in all_vectors(n, p)))
            total = Fraction(0)
            hits = 0
            for h in hs:
                B = matmul(A, mult_matrix(h, g, p), p)
                P = B
                for _ in range(n.bit_length()):
                    P = matmul(P, P, p)                                                # a power B^m, m >= n
                core = set(tuple(matvec(P, v, p)) for v in all_vectors(n, p))          # column space of B^n
                total += Fraction(len(core), p ** r)
                for b in column_space:
                    cost = new_cost()
                    y = step_2(lambda v: matvec(B, v, p), list(b), n, p, rnd, cost)
                    runs += 1
                    ok_iff &= (y is not None) == (b in core)
                    if y is not None:
                        hits += 1
                        ok_solution &= tuple(matvec(B, y, p)) == b
            answered += hits
            ok_prob &= Fraction(hits, len(column_space)) == total     # sum over h of p^(rank(B^n) - rank(A))
        # the same with multipliers P that need not be invertible: uniform matrices, and b in the column space of A
        for A in mats[:4]:
            column_space = sorted(set(tuple(matvec(A, v, p)) for v in all_vectors(n, p)))
            for _ in range(6):
                P = [[rnd.randrange(p) for _ in range(n)] for _ in range(n)]
                any_singular += rank(P, p) < n
                B = matmul(A, P, p)
                Q = B
                for _ in range(n.bit_length()):
                    Q = matmul(Q, Q, p)
                core = set(tuple(matvec(Q, v, p)) for v in all_vectors(n, p))
                for b in column_space:
                    y = step_2(lambda v: matvec(B, v, p), list(b), n, p, rnd, new_cost())
                    any_runs += 1
                    ok_any &= (y is not None) == (b in core)
                    ok_any &= y is None or tuple(matvec(A, matvec(P, y, p), p)) == b
    print("   %d runs, %d answered; then %d runs with uniform matrices P as multipliers, %d of them singular"
          % (runs, answered, any_runs, any_singular))
    check(ok_iff, "the solver answers exactly when b lies in the column space of (A M_h)^n")
    check(ok_solution, "every answer y satisfies A M_h y = b")
    check(ok_prob, "so the share of right-hand sides answered is p^(rank((A M_h)^n) - rank(A)), for every h")
    check(ok_any, "any matrix P as multiplier: an answer exactly when b is in the column space of (A P)^n; "
                  "then A P y = b")
    print()


# ====================================================================================================== part 3
def units_of(g, p):
    """Every h for which multiplication modulo g is invertible, by a rank computation."""
    n = len(g) - 1
    return [h for h in all_vectors(n, p) if any(h) and rank(mult_matrix(h, g, p), p) == n]


def ideal_witness(g, f, p):
    """For a factor f of g with 2 deg f <= deg g: a matrix with column space the ideal f R and null space inside
    it (Proposition 35 (i))."""
    n, d = len(g) - 1, len(f) - 1
    ideal = [pmod([0] * i + f + [0] * (n - d - i), g, p) for i in range(n - d)]     # t^i f, a basis of f R
    return matrix_with(ideal, ideal[:d], p)


def has_nilpotent_block(B, p):
    return rank(matmul(B, B, p), p) < rank(B, p)


def part_3():
    print("3. MULTIPLIERS THAT FAIL ON SOME MATRIX, WHATEVER IS DRAWN  (Proposition 35)")
    ones = lambda n: [1] * n                           # 1 + t + ... + t^(n-1) = (t^n - 1)/(t - 1)
    cases = [  # p, a factor f, its cofactor, the name of the modulus g = f * cofactor; 2 deg f <= deg g
        (2, [0, 1], [0, 0, 0, 0, 1], "t^5"), (3, [0, 1], [0, 0, 0, 1], "t^4"),
        (2, [1, 1], ones(6), "t^6 - 1"), (3, [2, 1], ones(4), "t^4 - 1"), (5, [4, 1], ones(3), "t^3 - 1"),
        (2, [1, 1, 1], [1, 0, 0, 1, 1], "(t^2+t+1)(t^4+t^3+1)"),
        (3, [1, 0, 1], [2, 1, 1], "(t^2+1)(t^2+t+2)"),
    ]
    ok_factor = ok_all = ok_some = ok_field = True
    print("     p   modulus                 units   failing on the witness   failing for an irreducible modulus")
    for p, f, cofactor, name in cases:
        g = [0] * (len(f) + len(cofactor) - 1)
        for i, x in enumerate(f):
            for j, y in enumerate(cofactor):
                g[i + j] = (g[i + j] + x * y) % p
        n = len(g) - 1
        ok_factor &= g[n] == 1 and not is_irreducible(g, p) and 2 * (len(f) - 1) <= n
        A = ideal_witness(g, f, p)
        units = units_of(g, p)
        bad = sum(has_nilpotent_block(matmul(A, mult_matrix(h, g, p), p), p) for h in units)
        ok_all &= bad == len(units)
        irr = irreducible(n, p)
        bad_irr = sum(has_nilpotent_block(matmul(A, mult_matrix(h, irr, p), p), p)
                      for h in all_vectors(n, p) if any(h))
        ok_field &= len(units_of(irr, p)) == p ** n - 1
        r = rank(A, p)
        ok_some &= bad_irr <= bound(p, r, n - r) * (p ** n - 1)
        print("    %2d   %-22s %5d        %5d                       %5d of %d"
              % (p, name, len(units), bad, bad_irr, p ** n - 1))
    check(ok_factor, "each modulus is the product of the two factors named, and is reducible")
    check(ok_all, "reducible modulus: a matrix on which EVERY unit multiplier leaves a nilpotent block")
    check(ok_field, "irreducible modulus: M_h is invertible for every nonzero h, so these matrices form a field")
    check(ok_some, "the same matrices with an irreducible modulus: within the bound of Theorem 23")
    # diagonal and triangular multipliers on a nilpotent Jordan block: B is nilpotent, so nothing is answered
    ok_diag = ok_tri = True
    for p, n in ((3, 5), (5, 3), (2, 6)):
        J = [[int(i == j + 1) for j in range(n)] for i in range(n)]
        for d in itertools.product(range(1, p), repeat=n):
            B = matmul(J, [[d[i] if i == j else 0 for j in range(n)] for i in range(n)], p)
            ok_diag &= stable_rank(B, p) == 0
        for h in units_of([0] * n + [1], p):
            ok_tri &= stable_rank(matmul(J, mult_matrix(h, [0] * n + [1], p), p), p) == 0
    check(ok_diag, "Jordan block times any invertible diagonal matrix: nilpotent (every diagonal, three cases)")
    check(ok_tri, "Jordan block times any unit triangular Toeplitz matrix: nilpotent (every unit modulo t^n)")
    print()


# ====================================================================================================== part 4
def multiplier_families(n, p, g, rnd):
    """The seven families as functions that return an n x n matrix (None stands for the identity)."""
    identity = [[int(i == j) for j in range(n)] for i in range(n)]
    shift_modulus = [0] * n + [1]                      # t^n
    circulant_modulus = [(-1) % p] + [0] * (n - 1) + [1]

    def nonzero():
        return rnd.randrange(1, p)

    def diagonal():
        return [[nonzero() if i == j else 0 for j in range(n)] for i in range(n)]

    def sparse():                                      # the identity plus two random entries in every row
        P = [row[:] for row in identity]
        for i in range(n):
            for j in rnd.sample([k for k in range(n) if k != i], 2):
                P[i][j] = nonzero()
        return P

    def shift():                                       # a unit modulo t^n: lower triangular Toeplitz
        return mult_matrix([nonzero()] + [rnd.randrange(p) for _ in range(n - 1)], shift_modulus, p)

    def circulant():                                   # a unit modulo t^n - 1
        while True:
            M = mult_matrix([rnd.randrange(p) for _ in range(n)], circulant_modulus, p)
            if rank(M, p) == n:
                return M

    def field():                                       # M_h, h nonzero in F_p[t]/(g)
        while True:
            h = [rnd.randrange(p) for _ in range(n)]
            if any(h):
                return mult_matrix(h, g, p)

    def dense():
        return random_invertible(n, p, rnd)

    return [("none", lambda: None), ("diagonal", diagonal), ("sparse", sparse), ("shift", shift),
            ("circulant", circulant), ("field", field), ("dense", dense)]


def test_matrices(n, p, g, rnd):
    a = n // 2
    jordan = [[int(i == j + 1) for j in range(n)] for i in range(n)]                # multiplication by t modulo t^n
    two = [[int(i == j + 1 and i != a) for j in range(n)] for i in range(n)]
    triangular = [[(rnd.randrange(1, p) if (j < i and rnd.random() < 3.0 / n) else 0) for j in range(n)]
                  for i in range(n)]
    square_zero = [[int(i == j + a) for j in range(n)] for i in range(n)]
    good = [[int(i == j and i < a) for j in range(n)] for i in range(n)]
    ideal = [[(-1 if k == i else 1 if k == i + 1 else 0) % p for k in range(n)]
             for i in range(n - 1)]                                                 # a basis of the ideal (t - 1) R
    circulant_witness = matrix_with(ideal, ideal[:1], p, rnd)
    L, N = scattered_pair(n, p, g)
    laplacian = [[((2 - (i in (0, n - 1))) if i == j else -int(abs(i - j) == 1)) % p for j in range(n)]
                 for i in range(n)]                                                 # of the path with n vertices
    return [("random, rank n/2", random_of_rank(n, a, p, rnd)),
            ("random, rank n-1", random_of_rank(n, n - 1, p, rnd)),
            ("no nilpotent block", good), ("Jordan block", jordan), ("two Jordan blocks", two),
            ("triangular, sparse", triangular), ("square zero", square_zero),
            ("witness for circulants", circulant_witness), ("scattered pair", matrix_with(L, N, p, rnd)),
            ("Laplacian of a path", laplacian)]


def answer_statistics(A, r, draw, draws, p):
    """Over the given number of draws: how many multipliers fail (nilpotent block or lost rank), and the mean of
    p^(rank((AP)^n) - rank(A)), the answer probability."""
    fails, alpha = 0, 0.0
    for _ in range(draws):
        P = draw()
        B = A if P is None else matmul(A, P, p)
        s = rank(B, p)
        clean = s == r
        while s:
            B = matmul(B, B, p)
            s2 = rank(B, p)
            if s2 == s:
                break
            clean, s = False, s2
        fails += not clean
        alpha += float(p) ** (s - r)
    return fails, alpha / draws


def quaternary_route(n, rnd):
    """For matrices over F_2: the field multiplier of Theorem 26 over F_4.  K = F_2[t]/(G) with deg G = 2n is the
    field with 4^n elements; w = x^((4^n - 1)/3), for the first element x for which this power is not 1, has
    order 3 and generates F_4, and 1, t, ..., t^(n-1) is a basis of K over F_4.
    Returns a function that carries a matrix A over F_2 to the matrix of A (x) F_4 on K, written over F_2 in the
    basis 1, t, ..., t^(2n-1), a function that draws M_h in the same basis, and the matrix of v -> w v.  Ranks
    over F_2 are twice the ranks over F_4."""
    G = irreducible(2 * n, 2)
    one = [1] + [0] * (2 * n - 1)
    for code in range(2, 4 ** n):
        w = ppowmod([(code >> i) & 1 for i in range(2 * n)], (4 ** n - 1) // 3, G, 2)
        if w != one:
            break
    assert ppowmod(w, 3, G, 2) == one
    powers = [[int(i == j) for j in range(2 * n)] for i in range(n)]                       # 1, t, ..., t^(n-1)
    Q = transpose(powers + [pmulmod(w, x, G, 2) for x in powers])                          # columns: t^i and w t^i
    Qinv = inverse(Q, 2)

    def lift(A):
        D = [row + [0] * n for row in A] + [[0] * n + row for row in A]                    # A on both components
        return matmul(matmul(Q, D, 2), Qinv, 2)

    def draw():
        while True:
            h = [rnd.randrange(2) for _ in range(2 * n)]
            if any(h):
                return mult_matrix(h, G, 2)
    return lift, draw, mult_matrix(w, G, 2)


def part_4():
    print("4. SEVEN FAMILIES OF MULTIPLIERS ON TEN MATRICES")
    n, draws = (16, 1000) if FULL else (12, 300)
    print("   n = %d, %d draws for each entry.  Each entry: the ANSWER PROBABILITY, the chance that one multiplier"
          % (n, draws))
    print("   leads to an answer for a random right-hand side in the column space; then the percentage of the")
    print("   multipliers that FAIL (nilpotent block of size above 1, or lost rank), without the percent sign.")
    print("   Random elements for one multiplier: none 0; diagonal, shift, circulant, field n; sparse 2n; dense n^2.")
    print("   Operations for one product by it: diagonal n; sparse 3n; shift, circulant, field one multiplication of")
    print("   polynomials of degree below n; dense n^2.")
    margin = next(k for k in range(draws + 1) if not at_most(k, draws, 0.5)) / draws - 0.5
    print("   The test of a sampled prediction: with %d draws, a share that exceeds a predicted 0.5 by %.3f or more"
          % (draws, margin))
    print("   is refused; finer statements are left to the exact parts 1 to 3.")
    small = 0.75 ** 10 + 10 * 0.25 * 0.75 ** 9 + 45 * 0.25 ** 2 * 0.75 ** 8
    check(abs(tail_ge(8, 10, 0.5) - 56 / 1024) < 1e-12 and abs(tail_le(2, 10, 0.25) - small) < 1e-12
          and not at_most(200, 300, 0.5) and not equal_to(100, 300, 0.5) and not equal_to(200, 300, 0.5)
          and at_most(150, 300, 0.5) and at_most(100, 300, 0.5) and equal_to(150, 300, 0.5),
          "the binomial test itself: exact tails in a small case; clear violations refused, agreement accepted")
    block = [[0, 0, 0], [1, 0, 0], [0, 1, 0]]          # nilpotent, rank 2
    plain = [[1, 0, 0], [0, 1, 0], [0, 0, 0]]          # rank 2, no nilpotent block
    check(answer_statistics(plain, 2, lambda: None, 1, 3) == (0, 1.0)
          and answer_statistics(block, 2, lambda: None, 1, 3) == (1, 3.0 ** -2)
          and answer_statistics(plain, 2, lambda: [[0] * 3 for _ in range(3)], 1, 3) == (1, 3.0 ** -2)
          and answer_statistics(plain, 2, lambda: [[1, 0, 0], [0, 0, 0], [0, 0, 1]], 1, 3) == (1, 3.0 ** -1),
          "failures and answer probability in four cases worked by hand, two with a multiplier that loses rank")
    rnd = random.Random(SEED + 4)
    ok_bound = ok_exact = ok_dense = ok_nil = ok_circ = ok_good = ok_four = ok_modulus = ok_graph = True
    # the route through F_4, first with every multiplier on small matrices over F_2
    ok_four_exact = True
    for m in (3, 4):
        lift, _, omega = quaternary_route(m, rnd)
        G = irreducible(2 * m, 2)
        for trial in range(8):
            A = random_of_rank(m, rnd.randint(1, m - 1), 2, rnd) if trial else [[int(i == j + 1) for j in range(m)]
                                                                                  for i in range(m)]
            r, A4, bad = rank(A, 2), lift(A), 0
            ok_four_exact &= rank(A4, 2) == 2 * r
            ok_four_exact &= [row[:m] for row in A4[:m]] == A and not any(x for row in A4[m:] for x in row[:m])
            ok_four_exact &= matmul(A4, omega, 2) == matmul(omega, A4, 2)      # A on F_2^m, and linear over F_4
            for h in itertools.product(range(2), repeat=2 * m):
                if any(h):
                    bad += has_nilpotent_block(matmul(A4, mult_matrix(list(h), G, 2), 2), 2)
            ok_four_exact &= bad <= bound(4, r, m - r) * (4 ** m - 1)
    for p in (2, 3, 5):
        g = irreducible(n, p)
        a = n // 2
        ok_modulus &= is_irreducible(g, p)
        side = random.Random(SEED + 40 + p)            # a generator of its own, so that the tables do not depend on it
        for _ in range(10):
            h, v = [side.randrange(p) for _ in range(n)], [side.randrange(p) for _ in range(n)]
            ok_modulus &= matvec(mult_matrix(h, g, p), v, p) == pmulmod(h, v, g, p)
        families = multiplier_families(n, p, g, rnd)
        names = [name for name, _ in families] + (["field F_4"] if p == 2 else [])
        if p == 2:
            lift, draw_four, omega = quaternary_route(n, rnd)
        print("   F_%d, modulus of the field multiplier: %s" % (p, " + ".join(
            ("%d" % c if k == 0 else ("" if c == 1 else "%d " % c) + "t^%d" % k) for k, c in enumerate(g) if c)))
        print("     %-22s rank  " % "matrix" + " ".join("%-9s" % name for name in names))
        lowest = {name: 1.0 for name in names}
        highest = {name: 0.0 for name in names}
        for label, A in test_matrices(n, p, g, rnd):
            r = rank(A, p)
            cells = []
            for name, draw in families:
                d = 1 if name == "none" else draws
                fails, alpha = answer_statistics(A, r, draw, d, p)
                cells.append("%.3f %3.0f" % (alpha, 100.0 * fails / d))
                lowest[name], highest[name] = min(lowest[name], alpha), max(highest[name], alpha)
                if name == "field":
                    ok_bound &= at_most(fails, d, bound(p, r, n - r))
                    if r == n - 1:
                        ok_exact &= equal_to(fails, d, bound(p, n - 1, 1))
                    if label == "scattered pair":
                        ok_exact &= equal_to(fails, d, bound(p, a, a))
                if name == "dense":
                    ok_dense &= equal_to(fails, d, kappa(p, n, r))
                if name in ("none", "diagonal", "shift") and label in ("Jordan block", "two Jordan blocks",
                                                                         "triangular, sparse", "square zero"):
                    ok_nil &= fails == d and abs(alpha - float(p) ** -r) < 1e-12
                if name == "circulant" and label == "witness for circulants":
                    ok_circ &= fails == d
                if name == "circulant" and label == "Laplacian of a path":
                    ok_graph &= r == n - 1 and fails == (d if n % p == 0 else 0)
                if name == "none" and label in ("no nilpotent block", "scattered pair"):
                    ok_good &= fails == 0 and alpha == 1.0
            if p == 2:                                 # the same matrix read over F_4
                d = draws
                A4 = lift(A)
                ok_four &= [row[:n] for row in A4[:n]] == A and matmul(A4, omega, 2) == matmul(omega, A4, 2)
                fails, alpha = answer_statistics(A4, 2 * r, draw_four, d, 2)
                cells.append("%.3f %3.0f" % (alpha, 100.0 * fails / d))
                lowest["field F_4"] = min(lowest["field F_4"], alpha)
                highest["field F_4"] = max(highest["field F_4"], alpha)
                ok_four &= at_most(fails, d, bound(4, r, n - r))
            print("     %-22s %3d   " % (label, r) + " ".join("%-9s" % c for c in cells))
        print("     %-22s       " % "smallest in the column"
              + " ".join("%-9s" % ("%.3f" % lowest[name]) for name in names))
        print("     Theorem 23 for the field multiplier: at most %.4f (rank n/2), exactly %.4f (rank n-1);"
              % (bound(p, a, a), bound(p, n - 1, 1)))
        print("     a uniform invertible matrix: exactly kappa = %.4f (rank n/2), %.4f (rank n-1)"
              % (kappa(p, n, a), kappa(p, n, n - 1)))
        if p == 2:
            print("     field F_4: the matrix over F_2 is read over F_4 and multiplied in the field with 4^n"
                  " elements;")
            print("     Theorem 23 with q = 4: at most %.4f (rank n/2), %.4f (rank n-1); a product by A costs two."
                  % (bound(4, a, a), bound(4, n - 1, 1)))
            print("     Multipliers tried for one answer when each right-hand side is tried once (the inverse of the")
            print("     entry), times the cost of a product by A: field %.1f to %.1f over these matrices (nothing is"
                  % (1 / highest["field"], 1 / lowest["field"]))
            print("     proved over F_2); field F_4 %.1f to %.1f (Theorem 26: below 3)."
                  % (2 / highest["field F_4"], 2 / lowest["field F_4"]))
    check(ok_modulus, "field: each modulus passes Rabin's test, and M_h v is the product h v modulo it")
    check(ok_bound, "field: the failures are consistent with the bound of Theorem 23 on every matrix")
    check(ok_exact, "field: consistent with the exact values for rank n-1 and for the scattered pair")
    check(ok_dense, "dense: consistent with failure probability exactly kappa on every matrix")
    check(ok_nil, "none, diagonal, shift on the four nilpotent matrices: nilpotent, answer probability p^-rank")
    check(ok_circ, "circulant on its witness: every invertible circulant fails (Proposition 35 (i))")
    check(ok_graph, "circulant on the Laplacian of a path: every one fails when p divides n, and none otherwise")
    check(ok_good, "none on the two matrices without a nilpotent block: answer probability 1")
    check(ok_four_exact, "through F_4, every multiplier, n = 3 and 4: the lifted matrix is A on F_2^n and linear over "
                         "F_4; within Theorem 23 for q = 4")
    check(ok_four, "through F_4, n = %d: the same two properties; the failures are consistent with Theorem 23 for q = 4"
          % n)
    print()


# ====================================================================================================== part 5
def part_5():
    print("5. ALGORITHM S END TO END, WITH EVERY PRODUCT BY A COUNTED")
    p, n = 5, (128 if FULL else 64)
    solves, cap = (8 if FULL else 6), 6
    rnd = random.Random(SEED + 5)
    g = irreducible(n, p)
    assert g == [p - 2] + [0] * (n - 1) + [1]          # t^n - 2
    print("   F_%d, n = %d, sparse black boxes; field multiplier modulo t^%d - 2 (irreducible by Rabin's test)."
          % (p, n, n))
    print("   A solve stops after %d multipliers.  Products by A are counted over all multipliers, the discarded"
          " ones too." % cap)
    jordan = [[(i - 1, 1)] if i else [] for i in range(n)]
    triangular = [[(j, rnd.randrange(1, p)) for j in sorted(rnd.sample(range(i), min(i, 4)))] for i in range(n)]
    singular = [[(j, rnd.randrange(1, p)) for j in sorted(rnd.sample(range(n), 4))] if i < n - 5 else []
                for i in range(n)]
    matrices = [("Jordan block", jordan), ("triangular, sparse", triangular), ("sparse, five zero rows", singular)]

    def nonzero():
        return rnd.randrange(1, p)

    def none(rnd):
        return lambda v: v

    def diagonal(rnd):
        d = [nonzero() for _ in range(n)]
        return lambda v: [x * y % p for x, y in zip(d, v)]

    def shift(rnd):
        return kronecker_multiplier([nonzero()] + [rnd.randrange(p) for _ in range(n - 1)], n, p, 0)

    def circulant(rnd):
        modulus = [p - 1] + [0] * (n - 1) + [1]
        while True:
            h = [rnd.randrange(p) for _ in range(n)]
            if len(pgcd(h, modulus, p)) == 1:           # a unit modulo t^n - 1
                return kronecker_multiplier(h, n, p, 1)

    def field(rnd):
        while True:
            h = [rnd.randrange(p) for _ in range(n)]
            if any(h):
                return kronecker_multiplier(h, n, p, 2)

    def dense(rnd):
        P = random_invertible(n, p, rnd)
        return lambda v: matvec(P, v, p)

    families = [("none", none), ("diagonal", diagonal), ("shift", shift), ("circulant", circulant), ("field", field),
                ("dense", dense)]
    ok_fast, side = True, random.Random(SEED + 50)     # the product by one multiplication of long integers
    for a in (0, 1, 2):
        modulus = [(-a) % p] + [0] * (n - 1) + [1]
        for _ in range(3):
            h, v = [side.randrange(p) for _ in range(n)], [side.randrange(p) for _ in range(n)]
            ok_fast &= kronecker_multiplier(h, n, p, a)(v) == pmulmod(h, v, modulus, p)
    ok_correct = ok_round = ok_field = ok_nilpotent = True
    field_rounds = field_multipliers = field_products = field_solves = 0
    print("     %-11s %-24s answered   multipliers   rounds   products by A, mean per solve"
          % ("multiplier", "matrix"))
    for name, draw in families:
        for label, rows in matrices:
            apply_A = sparse_apply(rows, p)
            m = 2 if name == "dense" else solves
            answered, total = 0, new_cost()
            for _ in range(m):
                b = apply_A([rnd.randrange(p) for _ in range(n)])
                if not any(b):
                    continue
                cost = new_cost()
                x = algorithm_S(apply_A, draw, b, n, p, rnd, cost, cap)
                if x is not None:
                    answered += 1
                    ok_correct &= apply_A(x) == b
                for key in ("multipliers", "rounds", "products"):
                    total[key] += cost[key]
                ok_round &= cost["most in a round"] <= 3 * n - 1
            print("     %-11s %-24s %d of %d     %5.1f        %5.1f    %8.0f"
                  % (name, label, answered, m, total["multipliers"] / m, total["rounds"] / m, total["products"] / m))
            if name == "field":
                ok_field &= answered == m
                field_solves += m
                field_rounds += total["rounds"]
                field_multipliers += total["multipliers"]
                field_products += total["products"]
            if name in ("none", "diagonal", "shift") and label != "sparse, five zero rows":
                ok_nilpotent &= answered == 0
    limit_rounds = 2 - math.log(phi(p))
    limit_products = 3 * n * limit_rounds * (p - 1) / (p - 2)
    print("   field: %.2f rounds per multiplier (Theorem 26: at most %.2f on average); %.0f products per solve"
          % (field_rounds / field_multipliers, limit_rounds, field_products / field_solves))
    print("   (Theorem 26: at most %.0f on average); %.2f multipliers per solve."
          % (limit_products, field_multipliers / field_solves))
    check(ok_fast, "the product by one multiplication of long integers is the product modulo t^n, t^n - 1, t^n - 2")
    check(ok_correct, "every answer returned, by any family, satisfies A x = b")
    check(ok_round, "no round used more than 3n - 1 products by A")
    check(ok_field, "field: every solve was answered within %d multipliers" % cap)
    check(ok_nilpotent, "none, diagonal, shift: no answer on the two nilpotent matrices (Proposition 35 (ii))")
    pentagonal = sum((-1) ** k * float(p) ** -(k * (3 * k - 1) // 2) for k in range(-12, 13))
    check(abs(phi(p) - pentagonal) < 1e-12 and abs(phi(2) - 0.2887880950866024) < 1e-12,
          "the constant phi(q), the product of the 1 - q^-j, in those bounds: equal to Euler's pentagonal series")
    check(field_rounds / field_multipliers <= limit_rounds and field_products / field_solves <= limit_products,
          "field: the mean rounds and the mean products are within the bounds of Theorem 26 (a)")
    print()


# ====================================================================================================== part 6
def part_6():
    print("6. THE SAMPLER, THE RANK, AND A CERTIFICATE FOR AN INCONSISTENT SYSTEM  (Theorem 26, Proposition 36)")
    p, n, d = 3, (24 if FULL else 20), (3 if FULL else 2)
    per_cell = 40
    rnd = random.Random(SEED + 6)
    g = irreducible(n, p)
    A = random_of_rank(n, n - d, p, rnd)
    At = transpose(A)

    def draw(rnd):
        while True:
            h = [rnd.randrange(p) for _ in range(n)]
            if any(h):
                M = mult_matrix(h, g, p)
                return lambda v: matvec(M, v, p)

    def sample(matrix):
        """v - S(matrix v) for a uniform v: a uniform vector of the null space of the matrix (Theorem 26 (b))."""
        v = [rnd.randrange(p) for _ in range(n)]
        b = matvec(matrix, v, p)
        x = algorithm_S(lambda z: matvec(matrix, z, p), draw, b, n, p, rnd, new_cost()) if any(b) else [0] * n
        return [(s - t) % p for s, t in zip(v, x)]

    count = p ** d * per_cell
    samples = [sample(A) for _ in range(count)]
    ok_null = all(not any(matvec(A, w, p)) for w in samples)
    tally = {}
    for w in samples:
        tally[tuple(w)] = tally.get(tuple(w), 0) + 1
    cells = sorted(tally.values())
    global LEVEL
    saved, LEVEL = LEVEL, LEVEL / p ** d               # one test for each of the p^d null vectors
    ok_uniform = len(tally) <= p ** d and all(equal_to(c, count, Fraction(1, p ** d)) for c in cells) \
        and (len(tally) == p ** d or equal_to(0, count, Fraction(1, p ** d)))
    LEVEL = saved
    print("   F_%d, n = %d, nullity %d: %d samples v - S(Av); the %d null vectors were drawn between %d and %d times"
          % (p, n, d, count, p ** d, cells[0] if len(tally) == p ** d else 0, cells[-1]))
    m = d + 1                                          # the rank from m samples
    groups = [samples[i:i + m] for i in range(0, count - m + 1, m)]
    right = sum(rank(group, p) == d for group in groups)
    law = Fraction(1)
    for j in range(m - d + 1, m + 1):
        law *= 1 - Fraction(1, p ** j)
    print("   the rank from %d samples: right in %d of %d groups (Theorem 26 (c): probability %.4f), never too small"
          % (m, right, len(groups), law))
    # an inconsistent system: b' outside the column space; a left null vector w with w b' != 0 certifies it
    while True:
        b_out = [rnd.randrange(p) for _ in range(n)]
        if rank([row + [x] for row, x in zip(A, b_out)], p) == n - d + 1:
            break
    lefts = [sample(At) for _ in range(300)]
    ok_left = all(not any(matvec(At, w, p)) for w in lefts)
    silent = sum(sum(map(int.__mul__, w, b_out)) % p == 0 for w in lefts)
    print("   inconsistent right-hand side: %d of 300 left null vectors w had w b = 0 (Proposition 36: probability"
          " 1/%d)" % (silent, p))
    check(ok_null and ok_left, "every sample lies in the null space (of A, and of its transpose)")
    check(ok_uniform, "the counts of the null vectors are consistent with the uniform distribution (Theorem 26 (b))")
    check(all(rank(group, p) <= d for group in groups) and equal_to(right, len(groups), law),
          "the rank estimate is never too small and is right with the probability of Theorem 26 (c)")
    check(equal_to(silent, 300, Fraction(1, p)),
          "a uniform left null vector misses an inconsistent right-hand side with probability 1/p")
    # deciding a system: one multiplier, then one left null vector, in turn, until one of the two settles it
    apply_A = lambda z: matvec(A, z, p)
    systems = 40
    ok_decided, attempts, wrong_answers = True, 0, 0
    for k in range(systems):
        consistent = k % 2 == 0
        while True:
            b = matvec(A, [rnd.randrange(p) for _ in range(n)], p) if consistent \
                else [rnd.randrange(p) for _ in range(n)]
            if any(b) and (rank([row + [x] for row, x in zip(A, b)], p) == n - d) == consistent:
                break
        verdict = None
        while verdict is None and attempts < 100 * systems:
            attempts += 1
            x = algorithm_S(apply_A, draw, b, n, p, rnd, new_cost(), 1)
            if x is not None:
                verdict = "solution"
                ok_decided &= matvec(A, x, p) == b
                wrong_answers += not consistent
            else:
                w = sample(At)
                if sum(map(int.__mul__, w, b)) % p:
                    verdict = "certificate"
                    ok_decided &= not any(matvec(At, w, p))
        ok_decided &= verdict == ("solution" if consistent else "certificate")
    print("   %d systems, every second one inconsistent: all decided, after %.2f attempts on average"
          % (systems, attempts / systems))
    check(ok_decided and wrong_answers == 0,
          "each system is settled by a solution or by a certificate, both verified, and never by the wrong one")
    print()


# ============================================================================================ part 7
def mulders_rows(rows, cols, lam, rnd):
    """A random lambda-sparse row matrix in the sense of Mulders (2000, Section 3), with entries 0 and 1: an
    entry of row i (counted from 1) is 1 with probability min(1/2, lam log(rows)/(rows - i + 1))."""
    return [[int(rnd.random() < min(0.5, lam * math.log(rows) / (rows - i))) for _ in range(cols)]
            for i in range(rows)]


def mulders_preconditioner(n, p, lam, rnd):
    """His random ({0,1}, n, lam)-sparse matrix P = Q Q^ for an n x n system: Q^ a sparse row matrix and Q
    the transpose of one.  Returns P and the number of nonzero entries of Q and Q^ together."""
    Q_hat = mulders_rows(n, n, lam, rnd)
    Q = transpose(mulders_rows(n, n, lam, rnd))
    return matmul(Q, Q_hat, p), sum(map(sum, Q)) + sum(map(sum, Q_hat))


def good_preconditioner(P, A, p):
    """Mulders' definition: the column space of P A and the null space of A span the whole space."""
    return rank(transpose(matmul(P, A, p)) + kernel(A, p), p) == len(A)


def fails_on(B, r, p):
    return rank(B, p) < r or rank(matmul(B, B, p), p) < r


def part_7():
    print("7. A PUBLISHED PRECONDITIONER: MULDERS (2000)")
    print("   Mulders preconditions a singular system for Wiedemann's method with a product P = Q Q^ of two sparse")
    print("   random matrices with entries 0 and 1, over a field of any size.  P is 'good' for A when the column")
    print("   space of P A and the null space of A span the space; then A P and P A have no nilpotent block of size")
    print("   above 1 (his Lemmas 2.2 to 2.5).  Here his P is one more family of multipliers, with lambda = 3.")
    rnd = random.Random(SEED + 7)
    lam = 3
    # (a) his lemmas, and the link with the failures of Section 13, on small cases
    ok_sym = ok_lemma = ok_link = True
    cases = good = 0
    for p, n in ((2, 6), (2, 7), (3, 5), (3, 6)):
        g = irreducible(n, p)
        for r in range(1, n):
            A = random_of_rank(n, r, p, rnd)
            left = kernel(transpose(A), p)
            for _ in range(40):
                P, _ = mulders_preconditioner(n, p, lam, rnd)
                AP, PA = matmul(A, P, p), matmul(P, A, p)
                is_good = good_preconditioner(P, A, p)
                cases += 1
                good += is_good
                ok_sym &= is_good == (rank(AP + left, p) == n)                # his Lemma 2.4
                if is_good:                                                    # his Lemmas 2.3 and 2.5
                    ok_lemma &= not fails_on(AP, r, p) and not fails_on(PA, r, p)
                ok_link &= is_good == (not fails_on(AP, r, p)) == (rank(matmul(AP, A, p), p) == r)
            for _ in range(20):                                                # an invertible multiplier
                h = [rnd.randrange(p) for _ in range(n)]
                if any(h):
                    M = mult_matrix(h, g, p)
                    ok_link &= good_preconditioner(M, A, p) == (not fails_on(matmul(A, M, p), r, p))
    print("   Small cases: %d draws of his P on matrices of every rank over F_2 and F_3, %d of them good." % (cases, good))
    check(ok_sym, "his Lemma 2.4: P is good for A exactly when the row space of A P and the left null space span")
    check(ok_lemma, "his Lemmas 2.3 and 2.5: for a good P neither A P nor P A fails, and the rank is kept")
    check(ok_link, "for every multiplier tried: good in his sense = does not fail (Section 16) = rank(A P A) is rank(A)")
    # (b) the ten matrices of part 4
    n, draws = (16, 1000) if FULL else (12, 300)
    print("   The ten matrices of part 4, n = %d, %d draws.  An entry is the answer probability, then the share" % (n, draws))
    print("   of multipliers that fail, in per cent.  For his P, to fail is to be not good.")
    ok_proved = True
    lowest, highest = {}, {}
    for p in (2, 3, 5):
        g = irreducible(n, p)
        mats = test_matrices(n, p, g, rnd)
        fams = dict(multiplier_families(n, p, g, rnd))
        names = ["field", "dense"] + (["field F_4"] if p == 2 else [])
        if p == 2:
            lift, draw_four, _ = quaternary_route(n, rnd)
        print("   F_%d" % p)
        print("     %-22s rank   %s Mulders" % ("matrix", "".join("%-13s" % x for x in names)))
        entries = 0
        for label, A in mats:
            r = rank(A, p)
            cells = []
            for name in names:
                if name == "field F_4":
                    fails, alpha = answer_statistics(lift(A), 2 * r, draw_four, draws, 2)
                else:
                    fails, alpha = answer_statistics(A, r, fams[name], draws, p)
                cells.append("%.3f %3.0f" % (alpha, 100.0 * fails / draws))
                lowest[(p, name)] = min(lowest.get((p, name), 1.0), alpha)
                highest[(p, name)] = max(highest.get((p, name), 0.0), alpha)
            fails = 0
            alpha = 0.0
            for _ in range(draws):
                P, nonzero = mulders_preconditioner(n, p, lam, rnd)
                entries += nonzero
                f, a = answer_statistics(A, r, lambda: P, 1, p)
                fails, alpha = fails + f, alpha + a
            alpha /= draws
            lowest[(p, "Mulders")] = min(lowest.get((p, "Mulders"), 1.0), alpha)
            highest[(p, "Mulders")] = max(highest.get((p, "Mulders"), 0.0), alpha)
            ok_proved &= tail_le(draws - fails, draws, 1 / 32) >= LEVEL        # good with probability >= 1/32
            print("     %-22s %3d    %s %.3f %3.0f"
                  % (label, r, "".join("%-13s" % c for c in cells), alpha, 100.0 * fails / draws))
        print("     smallest and largest answer probability: %s"
              % "; ".join("%s %.3f to %.3f" % (name, lowest[(p, name)], highest[(p, name)])
                          for name in names + ["Mulders"]))
        print("     Q and Q^ have %.0f nonzero entries together on average, of %d: at this size they are not sparse."
              % (entries / (10 * draws), 2 * n * n))
    check(ok_proved, "the share of good P is consistent with his proved bound, at least 1/32, on every matrix")
    # (c) the matrix built against the field multiplier, over F_2, as n grows
    sizes = (12, 16, 20, 24) if FULL else (12, 16, 20)
    print("   Over F_2, the matrix with the pair of Proposition 34 (ii), 100 draws: answer probability, failing share.")
    print("       n   field         Mulders")
    behind = 0
    for n in sizes:
        g = irreducible(n, 2)
        L, N = scattered_pair(n, 2, g)
        A = matrix_with(L, N, 2, rnd)
        r = n // 2
        f1, a1 = answer_statistics(A, r, dict(multiplier_families(n, 2, g, rnd))["field"], 100, 2)
        f2, a2 = answer_statistics(A, r, lambda: mulders_preconditioner(n, 2, lam, rnd)[0], 100, 2)
        behind += a1 < a2
        print("      %2d   %.3f %3d     %.3f %3d" % (n, a1, f1, a2, f2))
    print("   The field multiplier was behind his P in %d of these %d sizes (an observation; nothing is proved for the"
          % (behind, len(sizes)))
    print("   field multiplier over F_2 without the extension to F_4, and his P has a proof over every field).")
    print()


# ============================================================================================ a matrix of your own
def own_matrix(path, p, draws):
    """The families of part 4 on a matrix read from a file: one row on each line, entries separated by spaces or
    commas, lines that begin with # ignored; the entries are reduced modulo p."""
    print("A MATRIX OF YOUR OWN: %s, read modulo %d" % (path, p))
    with open(path) as handle:
        A = [[int(x) % p for x in line.replace(",", " ").split()] for line in handle
             if line.strip() and not line.lstrip().startswith("#")]
    n = len(A)
    if n < 2 or any(len(row) != n for row in A) or p < 2 or any(p % k == 0 for k in range(2, int(p ** 0.5) + 1)):
        print("   this needs a square matrix with at least two rows, and a prime p")
        sys.exit(2)
    r = rank(A, p)
    core = stable_rank(A, p, r)
    print("   n = %d, rank %d, rank of A^n %d: without a multiplier the solver answers %s"
          % (n, r, core, "every right-hand side" if core == r else "one right-hand side in %d" % p ** (r - core)))
    print("   in the column space.")
    if r in (0, n):
        print("   The matrix is zero or invertible: there is nothing to test.")
        return
    rnd = random.Random(SEED + 7)
    g = irreducible(n, p)
    print("   modulus of the field multiplier: %s; %d draws for each family" % (" + ".join(
        ("%d" % c if k == 0 else ("" if c == 1 else "%d " % c) + "t^%d" % k) for k, c in enumerate(g) if c), draws))
    print("     %-12s answer probability   failing multipliers   prediction for the failing share" % "multiplier")
    ok_bound = ok_exact = ok_dense = ok_four = True
    exact = min(r, n - r) == 1
    for name, draw in multiplier_families(n, p, g, rnd):
        d = 1 if name == "none" else draws
        fails, alpha = answer_statistics(A, r, draw, d, p)
        note = ""
        if name == "field":
            ok_bound &= at_most(fails, d, bound(p, r, n - r))
            note = "%s %.4f (%s)" % ("exactly" if exact else "at most", bound(p, r, n - r),
                                     "Proposition 34 (i)" if exact else "Theorem 23")
            if exact:
                ok_exact &= equal_to(fails, d, bound(p, r, n - r))
        if name == "dense":
            ok_dense &= equal_to(fails, d, kappa(p, n, r))
            note = "exactly %.4f (Proposition 34 (iii))" % kappa(p, n, r)
        print("     %-12s      %.3f            %5d of %-5d       %s" % (name, alpha, fails, d, note))
    if p == 2:
        lift, draw_four, _ = quaternary_route(n, rnd)
        fails, alpha = answer_statistics(lift(A), 2 * r, draw_four, draws, 2)
        ok_four &= at_most(fails, draws, bound(4, r, n - r))
        print("     %-12s      %.3f            %5d of %-5d       at most %.4f (Theorem 23 with q = 4)"
              % ("field F_4", alpha, fails, draws, bound(4, r, n - r)))
    check(ok_bound, "field: the failures are consistent with the bound of Theorem 23")
    if exact:
        check(ok_exact, "field: consistent with the exact value for rank 1 or n - 1")
    check(ok_dense, "dense: consistent with failure probability exactly kappa")
    if p == 2:
        check(ok_four, "through F_4: the failures are consistent with Theorem 23 for q = 4")
    print()


OWN = next((a[7:] for a in ARGS if a.startswith("matrix=")), None)
if OWN is not None:
    own_matrix(OWN, int(next((a[2:] for a in ARGS if a.startswith("p=")), 2)),
               int(next((a[6:] for a in ARGS if a.startswith("draws=")), 300)))
else:
    for number, part in enumerate((part_1, part_2, part_3, part_4, part_5, part_6, part_7), 1):
        if not ONLY or number in ONLY:
            part()
print("%d checks" % CHECKS)
if FAILED:
    print("RESULT: %d checks FAILED" % FAILED)
    sys.exit(1)
print("RESULT: every check of the benchmark passed")
