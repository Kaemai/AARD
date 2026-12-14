#!/usr/bin/env python3
"""
orbit_sketch_jacobi_trudi.py -- checks of Section 14 of Orbit_sketch_proof.pdf (version 6):
Jacobi-Trudi determinants over a finite field and the Durfee square.

Plain Python 3, no packages.  For a partition lambda with k parts,

    J_lambda = ( h_{lambda_i - i + j} ),  1 <= i, j <= k,     h_0 = 1,  h_m = 0 for m < 0,

and h_1, h_2, ... run over ALL values in F_p.  det J_lambda is the image of the Schur function s_lambda.  J_lambda is a
maximal minor of a triangular Toeplitz matrix, that is, of the Krylov matrix of the shift (Corollary 22).
D is the side of the Durfee square of lambda: the number of i with lambda_i >= i.

  1. THE DURFEE BOUND  (Proposition 27)
        corank J <= D;  the mean of (p^corank - 1)/(p - 1) is p^-1 + ... + p^-D exactly;  P(det = 0) <= p^-1 + ... + p^-D
  2. THE GIAMBELLI MATRIX  (why D appears)
  3. HOOKS OF DISTINCT SIZES ARE INDEPENDENT AND UNIFORM
  4. DISTINCT HOOK LENGTHS IN THE DURFEE SQUARE  (Proposition 28)
        then P(det = 0) = 1 - prod_{i <= D} (1 - p^-i) exactly
  5. THE PUBLISHED CONJECTURE, AND A SHARPER FORM THAT IS FALSE
  6. FOUR BOUNDS SIDE BY SIDE

Everything is enumerated: every tuple (h_1, ..., h_M), M = lambda_1 + k - 1, for every shape listed.  The C program
jacobi_trudi_search.c repeats parts 1, 4 and 5 on many more shapes.

    python3 orbit_sketch_jacobi_trudi.py
"""
import sys, itertools
from fractions import Fraction

CHECKS = FAILED = 0


def check(ok, text):
    global CHECKS, FAILED
    CHECKS += 1
    FAILED += not ok
    print("   check: %s -- %s" % (text, "ok" if ok else "FAILED"))


# ------------------------------------------------------------ partitions
def partitions(M):                         # every partition with lambda_1 + k - 1 <= M
    def rec(prefix, last, left):
        if left == 0:
            yield tuple(prefix)
            return
        for x in range(last, 0, -1):
            yield from rec(prefix + [x], x, left - 1)
    for k in range(1, M + 1):
        for l1 in range(1, M - k + 2):
            yield from rec([l1], l1, k - 1)


def conjugate(lam):
    return tuple(sum(1 for x in lam if x > j) for j in range(lam[0]))


def durfee(lam):
    return sum(1 for i, x in enumerate(lam) if x >= i + 1)


def frobenius(lam):                        # arms alpha_i = lambda_i - i, legs beta_j = lambda'_j - j  (1-based i, j <= D)
    D, lc = durfee(lam), conjugate(lam)
    return [lam[i] - (i + 1) for i in range(D)], [lc[j] - (j + 1) for j in range(D)]


def durfee_hooks(lam):                     # the hook lengths of the D^2 cells of the Durfee square
    al, be = frobenius(lam)
    return [a + b + 1 for a in al for b in be]


def hook(a, b):                            # the partition (a + 1, 1^b): arm a, leg b
    return (a + 1,) + (1,) * b


# ------------------------------------------------------------ the matrix and linear algebra over F_p
def jt_matrix(lam, h):                     # h = (h_1, ..., h_M)
    k = len(lam)

    def H(m):
        return 0 if m < 0 else (1 if m == 0 else h[m - 1])
    return [[H(lam[i] - i + j) for j in range(k)] for i in range(k)]      # 0-based i, j: lambda_i - (i+1) + (j+1)


def rank_det(M, p):                        # (rank, determinant) over F_p
    M = [r[:] for r in M]
    n = len(M)
    rk, det = 0, 1
    for c in range(n):
        piv = next((r for r in range(rk, n) if M[r][c] % p), None)
        if piv is None:
            det = 0
            continue
        if piv != rk:
            M[rk], M[piv] = M[piv], M[rk]
            det = -det
        det = det * M[rk][c] % p
        inv = pow(M[rk][c], p - 2, p)
        for r in range(rk + 1, n):
            f = M[r][c] * inv % p
            if f:
                M[r] = [(x - f * y) % p for x, y in zip(M[r], M[rk])]
        rk += 1
    return rk, (det % p if rk == n else 0)


def corank_histogram(lam, p):
    k, M = len(lam), lam[0] + len(lam) - 1
    hist = [0] * (k + 1)
    for h in itertools.product(range(p), repeat=M):
        hist[k - rank_det(jt_matrix(lam, h), p)[0]] += 1
    return hist, p ** M


def pi(p, j):                              # 1 - prod_{i <= j} (1 - p^-i): a uniform j x j matrix is singular
    x = Fraction(1)
    for i in range(1, j + 1):
        x *= 1 - Fraction(1, p ** i)
    return 1 - x


def geometric(p, j):                       # p^-1 + ... + p^-j
    return sum(Fraction(1, p ** i) for i in range(1, j + 1))


def frac(x):
    return "%d/%d" % (x.numerator, x.denominator)


CACHE = {}


def stats(lam, p):
    if (lam, p) not in CACHE:
        CACHE[(lam, p)] = corank_histogram(lam, p)
    return CACHE[(lam, p)]


def prob_zero(lam, p):
    hist, tot = stats(lam, p)
    return Fraction(tot - hist[0], tot)


BOXES = ((2, 9), (3, 6), (5, 4))            # (p, M): every partition with lambda_1 + k - 1 <= M over F_p


# ------------------------------------------------------------ 1. the Durfee bound
def part_1():
    print("1. THE DURFEE BOUND  (Proposition 27)")
    ok_corank = ok_mean = ok_bound = ok_conj = ok_hook = True
    shapes = tuples = 0
    for p, M in BOXES:
        for lam in partitions(M):
            hist, tot = stats(lam, p)
            D = durfee(lam)
            ok_corank &= not any(hist[D + 1:])
            mean = sum(Fraction(c, tot) * Fraction(p ** d - 1, p - 1) for d, c in enumerate(hist))
            ok_mean &= mean == geometric(p, D)
            P = Fraction(tot - hist[0], tot)
            ok_bound &= P <= geometric(p, D)
            ok_conj &= P == prob_zero(conjugate(lam), p)
            if D == 1:
                ok_hook &= P == Fraction(1, p)
            shapes += 1
            tuples += tot
    print("   every partition with lambda_1 + k - 1 <= 9 over F_2, <= 6 over F_3, <= 4 over F_5: %d shapes, %d tuples" % (shapes, tuples))
    check(ok_corank, "the corank of J never exceeds the side D of the Durfee square")
    check(ok_mean, "the mean of (p^corank - 1)/(p - 1) equals p^-1 + ... + p^-D exactly, for every shape")
    check(ok_bound, "P(det J = 0) <= p^-1 + ... + p^-D for every shape")
    check(ok_hook, "for hooks (D = 1) the bound is attained: P = 1/p")
    check(ok_conj, "a shape and its conjugate have the same probability (so the bound may be read on either)")
    print()


# ------------------------------------------------------------ 2. the Giambelli matrix
def part_2():
    print("2. THE GIAMBELLI MATRIX")
    print("   G = ( s_(alpha_i | beta_j) ), D x D, built from hook Schur functions.  det J = det G, and the coranks agree.")
    ok_det = ok_rank = True
    cases = 0
    for p, M in ((2, 8), (3, 6), (5, 4)):
        for lam in partitions(M):
            D = durfee(lam)
            al, be = frobenius(lam)
            k = len(lam)
            for h in itertools.product(range(p), repeat=M):
                hfull = list(h) + [0] * 40
                rkJ, detJ = rank_det(jt_matrix(lam, hfull), p)
                G = [[rank_det(jt_matrix(hook(a, b), hfull), p)[1] for b in be] for a in al]
                rkG, detG = rank_det(G, p)
                ok_det &= detJ == detG
                ok_rank &= k - rkJ == D - rkG
                cases += 1
    check(ok_det, "det J_lambda = det of the Giambelli matrix, for every shape and every tuple (%d cases)" % cases)
    check(ok_rank, "corank J_lambda = corank of the Giambelli matrix: at most D")
    print()


# ------------------------------------------------------------ 3. hooks of distinct sizes
def joint_counts(shapes, p, M):
    counts = {}
    for h in itertools.product(range(p), repeat=M):
        key = tuple(rank_det(jt_matrix(s, list(h) + [0] * 40), p)[1] for s in shapes)
        counts[key] = counts.get(key, 0) + 1
    return counts


def part_3():
    print("3. HOOKS OF DISTINCT SIZES ARE INDEPENDENT AND UNIFORM")
    ok = True
    families = 0
    for p, M, fam in ((2, 7, [hook(a, 2) for a in range(5)]),                 # one leg, arms 0..4: sizes 3..7
                      (2, 7, [hook(3, b) for b in range(4)]),                 # one arm, legs 0..3: sizes 4..7
                      (3, 6, [hook(a, 1) for a in range(5)]),                 # sizes 2..6
                      (3, 6, [hook(0, 0), hook(0, 1), hook(2, 0), hook(1, 2), hook(3, 1), hook(2, 3)]),   # sizes 1..6
                      (5, 4, [hook(0, 1), hook(2, 0), hook(1, 2)])):          # sizes 2, 3, 4
        counts = joint_counts(fam, p, M)
        ok &= len(counts) == p ** len(fam) and len(set(counts.values())) == 1
        families += 1
    check(ok, "the values of hooks of pairwise distinct sizes are jointly uniform (%d families, every tuple)" % families)
    counts = joint_counts([hook(2, 0), hook(1, 1)], 3, 3)                     # the shapes (3) and (2,1): both of size 3
    check(len(set(counts.values())) > 1 or len(counts) < 9,
          "two hooks of the same size need not be independent: (3) and (2,1) over F_3 are not jointly uniform")
    print()


# ------------------------------------------------------------ 4. distinct hook lengths in the Durfee square
def part_4():
    print("4. DISTINCT HOOK LENGTHS IN THE DURFEE SQUARE  (Proposition 28)")
    ok = True
    n_distinct = n_other_equal = shapes = 0
    for p, M in BOXES:
        for lam in partitions(M):
            hooks = durfee_hooks(lam)
            P, target = prob_zero(lam, p), pi(p, durfee(lam))
            shapes += 1
            if len(set(hooks)) == len(hooks):
                n_distinct += 1
                ok &= P == target
            elif P == target:
                n_other_equal += 1
    check(ok, "all %d shapes whose Durfee hook lengths are distinct have P = 1 - prod_{i<=D}(1 - p^-i) exactly" % n_distinct)
    print("   the condition is sufficient, not necessary: %d other shapes of the %d have the same value" % (n_other_equal, shapes))
    examples = [((3, 2), 2), ((4, 2), 2), ((5, 3, 1), 2), ((7, 5, 3), 2), ((4, 4, 2), 2)]
    for lam, p in examples:
        hooks = durfee_hooks(lam)
        print("     lambda = %-10s Durfee hook lengths %-28s P = %-6s 1 - prod = %-6s %s"
              % (lam, sorted(hooks, reverse=True), frac(prob_zero(lam, p)), frac(pi(p, durfee(lam))),
                 "" if len(set(hooks)) == len(hooks) else "(a repeated length)"))
    print()


# ------------------------------------------------------------ 5. the conjecture and a sharper form
def part_5():
    print("5. THE PUBLISHED CONJECTURE, AND A SHARPER FORM THAT IS FALSE")
    print("   Conjecture 5.10 of Anzis and others: P <= 1 - prod_{i<=k}(1 - p^-i), k the number of parts.  With the")
    print("   conjugate shape this becomes j = min(k, lambda_1).  The sharper form would have j = D.")
    ok_conj = only_28 = True
    equal = shapes = 0
    for p, M in BOXES:
        for lam in partitions(M):
            P = prob_zero(lam, p)
            j = min(len(lam), lam[0])
            ok_conj &= P <= pi(p, j)
            shapes += 1
            if P == pi(p, j):
                equal += 1
                hooks = durfee_hooks(lam)
                only_28 &= len(set(hooks)) == len(hooks) and durfee(lam) == j
    check(ok_conj, "the conjectured bound holds for all %d shapes of part 1 (it is attained by %d of them)" % (shapes, equal))
    check(only_28, "observed, not proved: in this range the bound is attained only by the shapes of Proposition 28 "
                   "with D = min(k, lambda_1)")
    lam = (6, 3, 3, 2, 1)
    ok_false = True
    for p in (2, 3):
        P = prob_zero(lam, p)
        D = durfee(lam)
        ok_false &= D == 3 and P - pi(p, D) == Fraction(p - 1, p ** 6) and P <= pi(p, min(len(lam), lam[0]))
        print("     lambda = (6,3,3,2,1) over F_%d: P = %s, sharper form %s, conjectured bound %s"
              % (p, frac(P), frac(pi(p, D)), frac(pi(p, 5))))
    check(ok_false, "the sharper form fails: for (6,3,3,2,1), D = 3, P exceeds 1 - prod_{i<=3}(1 - p^-i) by exactly (p-1)/p^6 "
                    "over F_2 and F_3, and stays below the conjectured bound")
    print()


# ------------------------------------------------------------ 6. four bounds side by side
def part_6():
    print("6. FOUR BOUNDS SIDE BY SIDE  (F_3)")
    print("     shape             D   exact P    Prop. 27     Cor. 22      1/p + D(D-1)/p^2   conjectured")
    ok = True
    p = 3
    for lam in ((4, 1, 1), (3, 3), (3, 2, 1), (4, 2), (4, 3, 1), (3, 3, 2), (4, 4, 1), (2, 2, 2, 1), (5, 2, 2)):
        D, k = durfee(lam), len(lam)
        P = prob_zero(lam, p)
        b27, b22 = geometric(p, D), geometric(p, min(k, lam[0]))
        banz = Fraction(1, p) + Fraction(D * (D - 1), p * p)
        conj = pi(p, min(k, lam[0]))
        ok &= P <= b27 <= b22 and b27 <= banz and P <= conj
        print("     %-16s  %d   %.5f    %.5f      %.5f      %.5f            %.5f"
              % (lam, D, float(P), float(b27), float(b22), float(banz), float(conj)))
    check(ok, "in each row: exact P <= Proposition 27 <= Corollary 22, and Proposition 27 <= 1/p + D(D-1)/p^2")
    # the bound of Proposition 27 against the conjectured value with the same index: the ratio grows with D to a limit
    ok_ratio = True
    limits = []
    for q in (2, 3, 4, 5, 7):
        phi = 1.0
        for i in range(1, 400):
            phi *= 1 - q ** -i
        limit = 1 / ((q - 1) * (1 - phi))
        ratios = [float(geometric(q, D) / pi(q, D)) for D in range(1, 41)]
        ok_ratio &= all(x <= y + 1e-15 for x, y in zip(ratios, ratios[1:])) and ratios[-1] <= limit + 1e-12
        limits.append("q = %d: %.4f" % (q, limit))
    check(ok_ratio, "(p^-1 + ... + p^-D) / (1 - prod_{i<=D}(1 - p^-i)) increases with D and stays below 1/((p-1)(1 - phi(p)))")
    print("     that limit:  " + ",  ".join(limits))
    print()


for part in (part_1, part_2, part_3, part_4, part_5, part_6):
    part()
print("%d checks" % CHECKS)
if FAILED:
    print("RESULT: %d CHECKS FAILED" % FAILED)
    sys.exit(1)
print("RESULT: every check of the Jacobi-Trudi application passed")
