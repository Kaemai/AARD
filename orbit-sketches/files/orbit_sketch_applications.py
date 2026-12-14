#!/usr/bin/env python3
"""
orbit_sketch_applications.py -- four problems solved with a random Krylov matrix (an orbit sketch).

Plain Python 3, no packages.  Each part states a problem, solves it with an orbit
sketch, and compares what happens with the results of Orbit_sketch_proof.pdf.
Small cases are enumerated in full: every seed, or every pair of seeds.  Larger
cases are sampled.  A sampled check passes when the observed count is within six
standard deviations of an exact value, or below a bound by the same margin.

    python3 orbit_sketch_applications.py          fixed random cases
    python3 orbit_sketch_applications.py 12345    other random cases

The orbit sketch O_m(Z, s) of a matrix Z and a seed s has rows s, sZ, ..., sZ^(m-1).
For Z the transpose of the companion matrix of a monic polynomial g, row j holds
the coefficients of t^j h mod g, where h is the polynomial with coefficients s
(the reduction in the proof of Theorem 4).  So that sketch is multiplication by a random polynomial
modulo g; the triangular Toeplitz matrices of Kaltofen and Saunders (1991) are
the case g = t^n.
"""
import sys, random, itertools
from math import prod, sqrt, ceil, log2

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 2026)
FAILED = []


def check(ok, text):
    print("   check: %s -- %s" % (text, "ok" if ok else "FAILED"))
    if not ok:
        FAILED.append(text)


def near(count, trials, prob):          # a sampled count against an exact probability
    return abs(count - trials * prob) <= 6 * sqrt(trials * prob * (1 - prob)) + 1


def below(count, trials, bound):        # a sampled count against an upper bound
    bound = min(bound, 1.0)
    return count <= trials * bound + 6 * sqrt(trials * bound * (1 - bound)) + 1


# ------------------------------------------------------------ arithmetic modulo a prime p
def mmul(A, B, p):
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(r, c)) % p for c in Bt] for r in A]


def vmat(s, A, p):
    return [sum(s[i] * A[i][j] for i in range(len(s))) % p for j in range(len(A[0]))]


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


def rank(M, p):
    M = [list(r) for r in M]
    rk = 0
    for c in range(len(M[0])):
        i0 = next((i for i in range(rk, len(M)) if M[i][c] % p), None)
        if i0 is None:
            continue
        M[rk], M[i0] = M[i0], M[rk]
        inv = pow(M[rk][c], -1, p)
        M[rk] = [(v * inv) % p for v in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] % p:
                f = M[i][c]
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[rk])]
        rk += 1
        if rk == len(M):
            break
    return rk


def orbit(Z, s, m, p):                  # the sketch O_m(Z, s): rows s, sZ, ..., sZ^(m-1)
    rows, cur = [], list(s)
    for _ in range(m):
        rows.append(cur)
        cur = vmat(cur, Z, p)
    return rows


def companion_T(g, p):                  # transpose of the companion matrix of g (lowest coefficient first)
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


def matrix_of_rank(n, r, p):
    while True:
        A = mmul([[rng.randrange(p) for _ in range(r)] for _ in range(n)],
                 [[rng.randrange(p) for _ in range(n)] for _ in range(r)], p)
        if rank(A, p) == r:
            return A


# polynomials over F_p, lowest coefficient first, for the irreducibility test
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
    while a and a[-1] == 0:
        a.pop()
    return q, a


def pmulmod(a, b, g, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    return pdivmod(out, g, p)[1]


def ppowmod(a, e, g, p):
    res = [1]
    while e:
        if e & 1:
            res = pmulmod(res, a, g, p)
        a = pmulmod(a, a, g, p)
        e >>= 1
    return res


def is_irreducible(g, p):
    """Rabin's test: g of degree n is irreducible exactly when t^(p^n) = t modulo g and
    t^(p^(n/l)) - t is coprime to g for every prime l dividing n."""
    n = len(g) - 1
    frob = [[0, 1]]                     # frob[k] = t^(p^k) mod g
    for _ in range(n):
        frob.append(ppowmod(frob[-1], p, g, p))

    def minus_t(a):
        a = list(a) + [0] * (2 - len(a))
        a[1] = (a[1] - 1) % p
        while a and a[-1] == 0:
            a.pop()
        return a
    if minus_t(frob[n]):
        return False
    for l in range(2, n + 1):
        if n % l == 0 and all(l % d for d in range(2, l)):
            a, b = list(g), minus_t(frob[n // l])
            while b:
                a, b = b, pdivmod(a, b, p)[1]
            if len(a) != 1:
                return False
    return True


def random_irreducible(n, p):
    while True:
        g = [rng.randrange(p) for _ in range(n)] + [1]
        if g[0] and is_irreducible(g, p):
            return g


# ------------------------------------------------------------ 1. the rank of a matrix, without pivoting
def rank_without_pivoting(M, p):
    """Elimination with no exchange of rows or columns.  It stops at the first zero pivot.
    Returns the number of pivots when what is left is zero (the rank of M), and None otherwise."""
    M = [list(r) for r in M]
    n, c = len(M), 0
    while c < n and M[c][c] % p:
        inv = pow(M[c][c], -1, p)
        for i in range(c + 1, n):
            if M[i][c]:
                f = M[i][c] * inv % p
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[c])]
        c += 1
    return c if all(v == 0 for row in M[c:] for v in row[c:]) else None


def part_1():
    print("1. THE RANK OF A MATRIX, WITHOUT PIVOTING  (Theorems 5 (ii), 6 and 8)")
    print("   Elimination without pivoting finds the rank r of A exactly when the leading minors of")
    print("   orders 1..r are nonzero.  Multiply A by an orbit sketch on each side and try again.")
    p, n, mats, per = 67, 24, 15, 10
    trials = mats * per
    half = n // 2
    shift, circ = [0] * n + [1], [p - 1] + [0] * (n - 1) + [1]
    block = companion_T(random_irreducible(half, p), p)
    kinds = [("modulus t^n, unit diagonal (Toeplitz, 1991)", companion_T(shift, p), companion_T(shift, p), True),
             ("modulus t^n - 1 (circulant)", companion_T(circ, p), companion_T(circ, p), False),
             ("modulus irreducible of degree n", companion_T(random_irreducible(n, p), p),
              companion_T(random_irreducible(n, p), p), False),
             ("two equal blocks of size n/2 (derogatory)", direct_sum([block, block]), direct_sum([block, block]), False)]
    print("   Field F_%d, n = %d.  For each line: %d random matrices A of rank r, %d pairs of seeds each." % (p, n, mats, per))
    for r in (8, 16):
        lin, quad = 2 * r / (p - 1), r * (r + 1) / p
        print("   rank r = %d.  Bound of 1991, r(r+1)/q = %.2f%s.  Linear bound 2r/(q-1) = %.3f.  Benchmark "
              "1 - (1 - 1/q)^r = %.3f." % (r, quad, " (says nothing)" if quad >= 1 else "", lin, 1 - (1 - 1 / p) ** r))
        for name, Z, Z2, unit in kinds:
            found = wrong = 0
            for t in range(trials):
                if t % per == 0:
                    A = matrix_of_rank(n, r, p)
                s, s2 = [rng.randrange(p) for _ in range(n)], [rng.randrange(p) for _ in range(n)]
                if unit:
                    s[0] = s2[0] = 1
                P, Q = orbit(Z, s, n, p), orbit(Z2, s2, n, p)
                out = rank_without_pivoting(mmul(mmul(P, A, p), [list(c) for c in zip(*Q)], p), p)
                found += out == r
                wrong += out is not None and out != r
            print("      %-44s rank found %3d of %d;  failure rate %.3f%s" % (
                name, found, trials, 1 - found / trials, ";  wrong rank reported %d" % wrong if wrong else ""))
            if "irreducible" in name:
                check(below(trials - found, trials, lin), "irreducible modulus, r = %d: failures within 2r/(q-1)" % r)
                check(wrong == 0, "irreducible modulus, r = %d: a reported rank is never wrong" % r)
            if "derogatory" in name and r <= half:
                check(below(trials - found, trials, lin), "repeated blocks, r = %d <= n/2: failures within 2r/(q-1) "
                      "(Theorem 8 (ii) does not need a nonderogatory matrix)" % r)
            if "derogatory" in name and r > half:
                check(found == 0, "repeated blocks, r = %d > n/2: the rank is never found (Theorem 5 (ii))" % r)

    print("   The bound per minor cannot be improved for every matrix.  Every pair of seeds, F_7, n = 3,")
    print("   A = diag(1, 1, 0), the minor of order 2:")
    p, n = 7, 3
    A = [[1, 0, 0], [0, 1, 0], [0, 0, 0]]
    seeds = [list(v) for v in itertools.product(range(p), repeat=n)]
    irr = companion_T(random_irreducible(n, p), p)
    for name, Z in (("Z = diag(1, 2, 3)", [[1, 0, 0], [0, 2, 0], [0, 0, 3]]), ("irreducible modulus", irr)):
        left = [mmul(orbit(Z, s, 2, p), A, p) for s in seeds]
        right = [orbit(Z, s, 2, p) for s in seeds]
        zero = 0
        for L in left:
            for R in right:
                a, b = sum(x * y for x, y in zip(L[0], R[0])), sum(x * y for x, y in zip(L[0], R[1]))
                c, d = sum(x * y for x, y in zip(L[1], R[0])), sum(x * y for x, y in zip(L[1], R[1]))
                zero += (a * d - b * c) % p == 0
        print("      %-22s the minor vanishes for %6d of %d pairs = %.4f" % (name, zero, p ** 6, zero / p ** 6))
        if "diag" in name:
            check(zero == p ** 6 - (p - 1) ** 4 * p ** 2, "diagonal matrix: exactly 1 - (1 - 1/q)^(2r) = %.4f"
                  % (1 - (1 - 1 / p) ** 4))
        else:
            check((p - 1) * zero <= 2 * (p ** 2 - 1) * p ** 4, "irreducible modulus: at most 2(1 - q^-2)/(q-1) = %.4f"
                  % (2 * (1 - p ** -2) / (p - 1)))

    print("   Field size that guarantees success with probability 1/2, when A has full rank r = n:")
    print("      %9s  %22s  %26s  %20s" % ("r", "Toeplitz 1991", "butterfly network 2002", "no small factors"))
    print("      %9s  %22s  %26s  %20s" % ("", "2r(r+1)", "4r ceil(log2 n)", "4r + 1"))
    for r in (100, 10 ** 4, 10 ** 6):
        sizes = (2 * r * (r + 1), 4 * r * ceil(log2(r)), 4 * r + 1)
        print("      %9d  %22s  %26s  %20s" % ((r,) + tuple("%d (%d bits)" % (v, ceil(log2(v))) for v in sizes)))


# ------------------------------------------------------------ 2. one seed instead of k seeds
def subspaces(n, k, p):
    for piv in itertools.combinations(range(n), k):
        free = [(i, j) for i in range(k) for j in range(piv[i] + 1, n) if j not in piv]
        for vals in itertools.product(range(p), repeat=len(free)):
            B = [[0] * n for _ in range(k)]
            for i in range(k):
                B[i][piv[i]] = 1
            for (i, j), v in zip(free, vals):
                B[i][j] = v
            yield B


def part_2():
    print("2. A k-ROW SKETCH THAT KEEPS A k-DIMENSIONAL SUBSPACE  (Theorems 5 (i) and 7)")
    print("   A random k x n matrix uses kn random symbols.  An orbit sketch uses n.")
    print("   Every seed and every subspace.  Share of seeds that fail, on the worst subspace and on average:")
    for p, n, k in ((7, 3, 2), (5, 4, 3)):
        seeds = [list(v) for v in itertools.product(range(p), repeat=n)]
        kinds = [("modulus t^n (Toeplitz)", companion_T([0] * n + [1], p)),
                 ("modulus t^n - 1 (n distinct roots)", companion_T([p - 1] + [0] * (n - 1) + [1], p)),
                 ("modulus irreducible", companion_T(random_irreducible(n, p), p))]
        union = sum(p ** -i for i in range(1, k + 1))
        full = 1 - prod(1 - p ** -i for i in range(1, k + 1))
        print("   F_%d, n = %d, k = %d.  Random k x n matrix: %.4f.  Bound without small factors: %.4f.  "
              "1 - (1 - 1/q)^k = %.4f." % (p, n, k, full, union, 1 - (1 - 1 / p) ** k))
        for name, Z in kinds:
            rows = [orbit(Z, s, k, p) for s in seeds]
            worst = total = count = 0
            for W in subspaces(n, k, p):
                bad = sum(1 for O in rows
                          if det([[sum(a * b for a, b in zip(O[j], w)) for w in W] for j in range(k)], p) == 0)
                worst, total, count = max(worst, bad), total + bad, count + 1
            print("      %-40s worst %.4f   average %.4f" % (name, worst / p ** n, total / count / p ** n))
            check(worst * p <= k * p ** n, "%s, k = %d: at most k/q (Theorem 5 (i))" % (name, k))
            if "irreducible" in name:
                check((p - 1) * worst <= (p ** k - 1) * p ** (n - k), "irreducible, k = %d: every subspace within the "
                      "bound of Theorem 7 (iii)" % k)
            if "roots" in name:
                check(worst >= p ** n - (p - 1) ** k * p ** (n - k), "split modulus, k = %d: some subspace reaches "
                      "1 - (1 - 1/q)^k" % k)

    p, n, k, trials = 29, 24, 12, 500
    print("   Sampled, F_%d, n = %d, k = %d, %d seeds each.  Share of seeds that fail:" % (p, n, k, trials))
    coords = [[int(i == j) for i in range(n)] for j in range(k)]                    # span of e_1..e_k
    split = [[(i + 1) * int(i == j) for j in range(n)] for i in range(n)]           # diag(1, ..., n)
    irr = companion_T(random_irreducible(n, p), p)
    union = sum(p ** -i for i in range(1, k + 1))
    exact_split, exact_full = 1 - (1 - 1 / p) ** k, 1 - prod(1 - p ** -i for i in range(1, k + 1))

    def failures(make_rows, W):
        bad = 0
        for _ in range(trials):
            O = make_rows()
            bad += det([[sum(a * b for a, b in zip(O[j], w)) for w in W] for j in range(k)], p) == 0
        return bad
    seed = lambda: [rng.randrange(p) for _ in range(n)]
    f_irr = failures(lambda: orbit(irr, seed(), k, p), coords)
    f_split = failures(lambda: orbit(split, seed(), k, p), coords)
    f_full = failures(lambda: [seed() for _ in range(k)], coords)
    print("      orbit sketch, irreducible modulus, %2d random symbols:  %.3f   (bound %.4f)" % (n, f_irr / trials, union))
    print("      orbit sketch, Z = diag(1..n),      %2d random symbols:  %.3f   (exact %.4f)" % (n, f_split / trials, exact_split))
    print("      random k x n matrix,              %3d random symbols:  %.3f   (exact %.4f)" % (k * n, f_full / trials, exact_full))
    check(below(f_irr, trials, union), "irreducible modulus: failures within the bound")
    check(near(f_split, trials, exact_split), "diagonal matrix: failures match 1 - (1 - 1/q)^k")
    check(near(f_full, trials, exact_full), "random matrix: failures match 1 - prod(1 - q^-i)")


# ------------------------------------------------------------ bit vectors over F_2 (parts 3 and 4)
def parity(v):
    return bin(v).count("1") & 1


def times_t(h, g, n):                   # t * h modulo g, for polynomials over F_2 stored as integers
    h <<= 1
    return h ^ g if h >> n else h


def gf2_mod(a, g):
    dg = g.bit_length()
    while a.bit_length() >= dg:
        a ^= g << (a.bit_length() - dg)
    return a


def gf2_mulmod(a, b, g):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        b >>= 1
    return gf2_mod(out, g)


def gf2_gcd(a, b):
    while b:
        a, b = b, gf2_mod(a, b)
    return a


def gf2_irreducible(g):                 # Rabin's test over F_2
    n = g.bit_length() - 1
    frob = [2]
    for _ in range(n):
        frob.append(gf2_mulmod(frob[-1], frob[-1], g))
    if frob[n] != 2:
        return False
    return all(gf2_gcd(g, frob[n // l] ^ 2) == 1
               for l in range(2, n + 1) if n % l == 0 and all(l % d for d in range(2, l)))


def gf2_random_irreducible(n):
    while True:
        g = (1 << n) | rng.getrandbits(n) | 1
        if gf2_irreducible(g):
            return g


def berlekamp_massey(bits):
    """Shortest recurrence of a 0/1 sequence.  Returns (L, c): L is the linear complexity and c, as an
    integer, the connection polynomial, with sum_i c_i a_(k-i) = 0 for k >= L."""
    c, b, L, m, hist = 1, 1, 0, 1, 0
    for k, a in enumerate(bits):
        hist = (hist << 1) | a
        if parity(c & hist) == 0:
            m += 1
        elif 2 * L <= k:
            c, b, L, m = c ^ (b << m), c, k + 1 - L, 1
        else:
            c ^= b << m
            m += 1
    return L, c


def fingerprint_rows(h, g, n, m):       # rows of O_m(Z, s) for Z from the modulus g: t^j h mod g
    rows = []
    for _ in range(m):
        rows.append(h)
        h = times_t(h, g, n)
    return rows


# ------------------------------------------------------------ 3. fingerprints
def part_3():
    print("3. FINGERPRINTS  (Proposition 1, Corollary 13)")
    print("   Two strings of n bits are compared through m-bit fingerprints O_m(Z, s) x under a shared seed.")
    print("   Two different strings get the same fingerprint with probability 2^-min(m, d), where d is the")
    print("   linear complexity of their difference under the matrix.")
    n = 8                               # the fast form of the sketch against the definition
    g = gf2_random_irreducible(n)
    Z = companion_T([(g >> i) & 1 for i in range(n + 1)], 2)
    h = rng.getrandbits(n) | 1
    slow = orbit(Z, [(h >> i) & 1 for i in range(n)], n, 2)
    fast = fingerprint_rows(h, g, n, n)
    check(all(sum(b << i for i, b in enumerate(r)) == f for r, f in zip(slow, fast)),
          "rows of O(Z, s) equal t^j h mod g (n = 8)")

    n, m = 9, 4
    print("   Every seed and every nonzero difference, n = %d, m = %d.  Ideally each difference collides for 2^(n-m) = %d seeds:" % (n, m, 2 ** (n - m)))
    for name, g in (("modulus irreducible", gf2_random_irreducible(n)), ("modulus t^n + 1 (circulant)", (1 << n) | 1),
                    ("modulus t^n (Toeplitz type)", 1 << n)):
        table = [fingerprint_rows(h, g, n, m) for h in range(1 << n)]
        counts = [sum(1 for rows in table if not any(parity(r & x) for r in rows)) for x in range(1, 1 << n)]
        worse = sum(1 for c in counts if c > 2 ** (n - m))
        print("      %-30s differences that collide too often: %3d of %d;  worst: %d seeds of %d" % (
            name, worse, len(counts), max(counts), 1 << n))
        if "irreducible" in name:
            check(set(counts) == {2 ** (n - m)}, "irreducible modulus: every difference collides for exactly 2^(n-m) seeds")
        else:
            check(max(counts) == 2 ** (n - 1), "%s: some difference collides for half of the seeds" % name.split(" (")[0])

    n, m, trials = 64, 8, 60000
    print("   Sampled, n = %d, m = %d, %d seeds per line.  Collisions observed and predicted:" % (n, m, trials))
    ones, alt, low = (1 << n) - 1, sum(1 << i for i in range(0, n, 2)), 1
    rnd = rng.getrandbits(n) | (1 << (n - 1))
    plan = [("irreducible", gf2_random_irreducible(n), (("random", rnd), ("all bits", ones), ("alternate bits", alt), ("lowest bit", low))),
            ("t^n + 1", (1 << n) | 1, (("random", rnd), ("all bits", ones), ("alternate bits", alt))),
            ("t^n", 1 << n, (("random", rnd), ("lowest bit", low), ("lowest 3 bits", 7)))]
    for name, g, diffs in plan:
        for label, x in diffs:
            w, e = [], 1                 # w_e = <t^e mod g, x>: its linear complexity is d_x
            for _ in range(2 * n):
                w.append(parity(e & x))
                e = times_t(e, g, n)
            d = berlekamp_massey(w)[0]
            hits = 0
            for _ in range(trials):
                h = rng.getrandbits(n)
                for _ in range(m):
                    if parity(h & x):
                        break
                    h = times_t(h, g, n)
                else:
                    hits += 1
            predicted = 2.0 ** -min(m, d)
            print("      modulus %-12s difference in %-15s d = %2d   observed %.5f   predicted %.5f" % (
                name, label, d, hits / trials, predicted))
            check(near(hits, trials, predicted), "modulus %s, %s: collision rate 2^-min(m, d)" % (name, label))


# ------------------------------------------------------------ 4. a recurrence read from one projection
def gf2_factor(f):
    """Irreducible factors of a polynomial over F_2, with multiplicity, by trial division."""
    out, d = [], 1
    while f.bit_length() - 1 >= 2 * d:
        for g in range(1 << d, 1 << (d + 1)):
            while f.bit_length() > d and gf2_mod(f, g) == 0:
                q, a = 0, f              # divide f by g
                while a.bit_length() >= g.bit_length():
                    sh = a.bit_length() - g.bit_length()
                    q |= 1 << sh
                    a ^= g << sh
                f = q
                out.append(g)
        d += 1
    if f.bit_length() - 1 >= 1:
        out.append(f)
    return out


def part_4():
    print("4. A RECURRENCE READ FROM ONE PROJECTION  (Proposition 2, Corollary 3)")
    print("   Wiedemann's method finds the minimal polynomial mu of b, Bb, B^2 b, ... from the scalars u B^i b")
    print("   for one random u.  It returns the divisor h of mu for exactly Phi(h) 2^(n-d) of the 2^n seeds.")
    n = 16
    g = gf2_random_irreducible(n)
    cases = [("random sparse B", [sum(1 << j for j in rng.sample(range(n), 3)) for _ in range(n)]),
             ("B from an irreducible modulus", [sum(v << j for j, v in enumerate(row)) for row in
                                                companion_T([(g >> i) & 1 for i in range(n + 1)], 2)]),
             ("B a cyclic shift", [1 << ((i + 1) % n) for i in range(n)])]
    for name, B in cases:
        b = rng.getrandbits(n) | 1
        vecs = [b]
        for _ in range(2 * n - 1):       # B^i b, with B stored as one integer per row
            vecs.append(sum(parity(row & vecs[-1]) << i for i, row in enumerate(B)))
        basis, mu = [], None             # mu from a linear dependence among b, Bb, ..., by elimination
        for i, v in enumerate(vecs[:n + 1]):
            combo = 1 << i
            for bv, bc in basis:
                if v ^ bv < v:
                    v, combo = v ^ bv, combo ^ bc
            if v == 0:
                mu = combo
                break
            basis.append((v, combo))
            basis.sort(reverse=True)
        d = mu.bit_length() - 1
        tally = {}
        for u in range(1 << n):
            L, c = berlekamp_massey([parity(u & v) for v in vecs[:2 * d]])
            h = sum(((c >> i) & 1) << (L - i) for i in range(L + 1))
            tally[h] = tally.get(h, 0) + 1
        factors = gf2_factor(mu)
        distinct = sorted(set(factors))
        divisors = {1}
        for f in factors:
            divisors |= {gf2_mulmod(x, f, 1 << 40) for x in divisors}
        expected = {}
        for h in divisors:
            phi = 2 ** (h.bit_length() - 1)
            for f in distinct:
                if gf2_mod(h, f) == 0:
                    phi = phi * (2 ** (f.bit_length() - 1) - 1) // 2 ** (f.bit_length() - 1)
            expected[h] = phi * 2 ** (n - d)
        print("      %-30s degree of mu %2d, %d irreducible factors of degrees %s;  full mu for %d of %d seeds = %.4f"
              % (name, d, len(distinct), sorted(f.bit_length() - 1 for f in distinct), tally.get(mu, 0), 1 << n,
                 tally.get(mu, 0) / (1 << n)))
        check(tally == expected, "%s: the count for every divisor of mu is Phi(h) 2^(n-d)" % name)


for part in (part_1, part_2, part_3, part_4):
    part()
    print()
if FAILED:
    print("RESULT: %d CHECKS FAILED" % len(FAILED))
    sys.exit(1)
print("RESULT: every application check passed")
