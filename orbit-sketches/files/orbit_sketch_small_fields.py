#!/usr/bin/env python3
"""
orbit_sketch_small_fields.py -- checks of Section 13 of Orbit_sketch_proof.pdf (version 6):
black-box linear algebra over small fields.

Plain Python 3, no packages.  Let g be irreducible of degree n over F_q, and identify F_q^n with the field
K = F_q[t]/(g) through the basis 1, t, ..., t^(n-1).  For h in K the matrix M_h of v -> h v is the transpose of
the square Krylov matrix O_n(Z, s) of the paper (Z the transpose of the companion matrix of g, s the coefficient
vector of h): column j of M_h holds the coefficients of t^j h mod g.

  1. GENERAL POSITION  (Theorem 23)
        for subspaces C, N at most (q^a - 1)(q^b - 1)/(q - 1) of the h != 0 have  h C  meeting  N
  2. NO NILPOTENT BLOCKS, AND WHAT NO PRECONDITIONER CAN BEAT  (Corollary 24, Proposition 25)
  3. PROJECTIONS OF A KRYLOV SEQUENCE  (Proposition 2, as it is used in the proof of Theorem 26)
  4. THE SOLVER ON SMALL MATRICES, EVERY MULTIPLIER  (Theorem 26 (a))
  5. THE NULL-SPACE SAMPLER IS EXACTLY UNIFORM  (Theorem 26 (b))
  6. THE RANK FROM NULL-SPACE SAMPLES  (Theorem 26 (c))
  7. LARGER INSTANCES: F_5 with n = 512, and a matrix over F_2 handled through F_4 with n = 729
  8. ONE NONSINGULAR LEADING BLOCK WITH THE TOEPLITZ MATRICES OF 1991  (Theorem 20, used when the rank is known)

Parts 1, 2, 3 and 5 enumerate: every multiplier h, every matrix, every functional or every vector.  Parts 4 and 6
run the solver on many inputs and check every answer by multiplication.  Parts 7 and 8 are sampled.  A sampled
check passes when the observed count is within six standard deviations of the stated bound.

    python3 orbit_sketch_small_fields.py            fixed random cases, about 20 seconds
    python3 orbit_sketch_small_fields.py 12345      other random cases
    python3 orbit_sketch_small_fields.py large      part 7 with n = 2048 over F_5 and a 2000 x 2000 matrix over F_2
                                                    (a few minutes; the recorded output is small_fields_large_run.txt)
"""
import sys, random, itertools, struct, time
from fractions import Fraction
from math import sqrt, log

ARGS = sys.argv[1:]
LARGE = "large" in ARGS
SEED = int(next((a for a in ARGS if a.isdigit()), 2026))
rng = random.Random(SEED)
CHECKS = FAILED = 0


def check(ok, text):
    global CHECKS, FAILED
    CHECKS += 1
    FAILED += not ok
    print("   check: %s -- %s" % (text, "ok" if ok else "FAILED"))


def at_most(count, trials, bound):       # sampled: count <= bound * trials, up to six standard deviations
    return count <= bound * trials + 6 * sqrt(trials * bound * (1 - bound)) + 1e-9


# ------------------------------------------------------------ the fields F_q, q = 2, 3, 4, 5, 7, 8, 9, 13
class Field:
    """Elements are 0 .. q-1.  For q = p^d the element c_0 + c_1 x + ... is coded c_0 + c_1 p + ...; the tables are built
    from the polynomial x^2 + x + 1 (q = 4), x^3 + x + 1 (q = 8), x^2 + 1 (q = 9)."""

    def __init__(self, q):
        self.q = q
        p, d, red = {2: (2, 1, None), 3: (3, 1, None), 5: (5, 1, None), 7: (7, 1, None), 13: (13, 1, None),
                     4: (2, 2, (1, 1)), 8: (2, 3, (1, 1, 0)), 9: (3, 2, (2, 0))}[q]   # x^d = red_0 + red_1 x + ...
        self.p, self.d = p, d

        def dec(a):
            return [(a // p ** i) % p for i in range(d)]

        def enc(c):
            return sum(x * p ** i for i, x in enumerate(c))

        def times(a, b):
            if d == 1:
                return a * b % p
            ca, cb = dec(a), dec(b)
            prod = [0] * (2 * d - 1)
            for i, x in enumerate(ca):
                for j, y in enumerate(cb):
                    prod[i + j] = (prod[i + j] + x * y) % p
            for e in range(2 * d - 2, d - 1, -1):
                c = prod[e]
                prod[e] = 0
                for i in range(d):
                    prod[e - d + i] = (prod[e - d + i] + c * red[i]) % p
            return enc(prod[:d])

        self.add = [[enc([(x + y) % p for x, y in zip(dec(a), dec(b))]) for b in range(q)] for a in range(q)]
        self.mul = [[times(a, b) for b in range(q)] for a in range(q)]
        self.neg = [next(b for b in range(q) if self.add[a][b] == 0) for a in range(q)]
        self.inv = [0] + [next(b for b in range(q) if self.mul[a][b] == 1) for a in range(1, q)]
        self.sub = [[self.add[a][self.neg[b]] for b in range(q)] for a in range(q)]

    def order(self, a):                    # multiplicative order of a != 0
        e, x = 1, a
        while x != 1:
            x = self.mul[x][a]
            e += 1
        return e


FIELDS = {}


def field(q):
    if q not in FIELDS:
        FIELDS[q] = Field(q)
    return FIELDS[q]


# ------------------------------------------------------------ dense linear algebra and polynomials over F_q
def rank(M, F):
    add, mul, neg, inv = F.add, F.mul, F.neg, F.inv
    M = [r[:] for r in M]
    rk = 0
    rows, cols = len(M), (len(M[0]) if M else 0)
    for c in range(cols):
        piv = next((r for r in range(rk, rows) if M[r][c]), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        pr = M[rk]
        iv = inv[pr[c]]
        for r in range(rk + 1, rows):
            if M[r][c]:
                f = neg[mul[M[r][c]][iv]]
                mf = mul[f]
                row = M[r]
                M[r] = [add[x][mf[y]] for x, y in zip(row, pr)]
        rk += 1
        if rk == rows:
            break
    return rk


def matmul(A, B, F):
    add, mul = F.add, F.mul
    Bt = list(zip(*B))
    out = []
    for row in A:
        r = []
        for col in Bt:
            s = 0
            for x, y in zip(row, col):
                if x and y:
                    s = add[s][mul[x][y]]
            r.append(s)
        out.append(r)
    return out


def matvec(A, v, F):
    add, mul = F.add, F.mul
    out = []
    for row in A:
        s = 0
        for x, y in zip(row, v):
            if x and y:
                s = add[s][mul[x][y]]
        out.append(s)
    return out


def nullspace(M, F):                      # a basis of {x : M x = 0}, as a list of vectors
    add, mul, neg, inv = F.add, F.mul, F.neg, F.inv
    M = [r[:] for r in M]
    rows, cols = len(M), len(M[0])
    piv_cols, rk = [], 0
    for c in range(cols):
        piv = next((r for r in range(rk, rows) if M[r][c]), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        iv = inv[M[rk][c]]
        M[rk] = [mul[iv][x] for x in M[rk]]
        for r in range(rows):
            if r != rk and M[r][c]:
                f = neg[M[r][c]]
                M[r] = [add[x][mul[f][y]] for x, y in zip(M[r], M[rk])]
        piv_cols.append(c)
        rk += 1
    basis = []
    for c in range(cols):
        if c in piv_cols:
            continue
        v = [0] * cols
        v[c] = 1
        for i, pc in enumerate(piv_cols):
            v[pc] = neg[M[i][c]]
        basis.append(v)
    return basis


def random_invertible(n, F):
    while True:
        P = [[rng.randrange(F.q) for _ in range(n)] for _ in range(n)]
        if rank(P, F) == n:
            return P


def random_of_rank(n, r, F):
    while True:
        X = [[rng.randrange(F.q) for _ in range(r)] for _ in range(n)]
        Y = [[rng.randrange(F.q) for _ in range(n)] for _ in range(r)]
        A = matmul(X, Y, F)
        if rank(A, F) == r:
            return A


def jordan_nilpotent(sizes, n):           # direct sum of nilpotent Jordan blocks, padded with zeros to size n
    A = [[0] * n for _ in range(n)]
    pos = 0
    for s in sizes:
        for i in range(s - 1):
            A[pos + i + 1][pos + i] = 1
        pos += s
    return A


def ptrim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def pmod(a, g, F):                        # remainder of a modulo g (g != 0)
    add, mul, neg, inv = F.add, F.mul, F.neg, F.inv
    a = ptrim(a)
    g = ptrim(g)
    dg = len(g) - 1
    ig = inv[g[-1]]
    while len(a) - 1 >= dg:
        c = mul[a[-1]][ig]
        if c:
            nc = neg[c]
            sh = len(a) - 1 - dg
            for i, x in enumerate(g):
                if x:
                    a[sh + i] = add[a[sh + i]][mul[nc][x]]
        a.pop()
        a = ptrim(a)
    return a


def pgcd(a, b, F):                        # monic gcd
    a, b = ptrim(a), ptrim(b)
    while b:
        a, b = b, pmod(a, b, F)
    iv = F.inv[a[-1]]
    return [F.mul[iv][x] for x in a]


def pmulmod(a, b, g, F):                  # a b mod g, g monic of degree n, inputs of length n
    add, mul, neg = F.add, F.mul, F.neg
    n = len(g) - 1
    prod = [0] * (2 * n - 1)
    for i, x in enumerate(a):
        if x:
            mx = mul[x]
            for j, y in enumerate(b):
                if y:
                    prod[i + j] = add[prod[i + j]][mx[y]]
    for e in range(2 * n - 2, n - 1, -1):
        c = prod[e]
        if c:
            nc = neg[c]
            for i in range(n):
                if g[i]:
                    prod[e - n + i] = add[prod[e - n + i]][mul[nc][g[i]]]
    return prod[:n]


def is_irreducible(g, F):                 # brute force: no monic factor of degree at most n/2
    n = len(g) - 1
    for d in range(1, n // 2 + 1):
        for low in itertools.product(range(F.q), repeat=d):
            if not pmod(g, list(low) + [1], F):
                return False
    return True


def first_irreducible(n, F):              # the first irreducible monic polynomial of degree n in a fixed order
    for low in itertools.product(range(F.q), repeat=n):
        g = list(reversed(low)) + [1]
        if g[0] and is_irreducible(g, F):
            return g
    raise ValueError


def binomial_is_irreducible(N, a, F):
    """Rabin's test for t^N - a.  In F_q[t]/(t^N - a) every power of t is a monomial, t^E = a^(E div N) t^(E mod N), and
    t^(N e) = 1 for e the order of a; so t^(q^m) is found with integers, and only the gcds need polynomial arithmetic."""
    q, e = F.q, F.order(a)
    g = [F.neg[a]] + [0] * (N - 1) + [1]

    def frobenius_power(m):               # t^(q^m) mod g, as a dense polynomial
        E = pow(q, m, N * e)
        c = 1
        for _ in range(E // N):
            c = F.mul[c][a]
        out = [0] * N
        out[E % N] = c
        return out

    if ptrim(frobenius_power(N)) != [0, 1]:
        return False
    primes = [l for l in range(2, N + 1) if N % l == 0 and all(l % d for d in range(2, int(sqrt(l)) + 1))]
    for l in primes:
        d = frobenius_power(N // l)
        d[1] = F.sub[d[1]][1]
        if not ptrim(d) or len(pgcd(g, d, F)) != 1:
            return False
    return True


# ------------------------------------------------------------ Berlekamp-Massey over F_q
def berlekamp_massey(seq, F):
    """Returns (L, C) with C[0] = 1 and sum_{i=0}^{L} C[i] seq[j-i] = 0 for L <= j < len(seq), L least."""
    add, mul, neg, inv = F.add, F.mul, F.neg, F.inv
    C, B = [1], [1]
    L, m, b = 0, 1, 1
    for j, sj in enumerate(seq):
        d = sj
        for i in range(1, min(L, len(C) - 1) + 1):
            ci = C[i]
            if ci:
                x = seq[j - i]
                if x:
                    d = add[d][mul[ci][x]]
        if d == 0:
            m += 1
            continue
        coef = neg[mul[d][inv[b]]]
        mc = mul[coef]
        T = C[:] if 2 * L <= j else None
        if len(C) < len(B) + m:
            C = C + [0] * (len(B) + m - len(C))
        for i, x in enumerate(B):
            if x:
                C[i + m] = add[C[i + m]][mc[x]]
        if T is not None:
            L, B, b, m = j + 1 - L, T, d, 1
        else:
            m += 1
    C = C + [0] * (L + 1 - len(C))
    return L, C[:L + 1]


# ------------------------------------------------------------ three kinds of vectors, one solver
class TableSpace:
    """Vectors are lists over F_q; K = F_q[t]/(g) for any monic irreducible g; schoolbook products.  For small n."""

    def __init__(self, F, g):
        self.F, self.g, self.N = F, g, len(g) - 1
        self.calls = 0

    def zero(self):
        return [0] * self.N

    def is_zero(self, v):
        return not any(v)

    def add(self, v, w):
        add = self.F.add
        return [add[x][y] for x, y in zip(v, w)]

    def sub(self, v, w):
        sub = self.F.sub
        return [sub[x][y] for x, y in zip(v, w)]

    def scale(self, a, v):
        ma = self.F.mul[a]
        return [ma[x] for x in v]

    def dot(self, u, v):
        add, mul = self.F.add, self.F.mul
        s = 0
        for x, y in zip(u, v):
            if x and y:
                s = add[s][mul[x][y]]
        return s

    def random_vector(self, rnd):
        return [rnd.randrange(self.F.q) for _ in range(self.N)]

    def random_multiplier(self, rnd):
        while True:
            h = self.random_vector(rnd)
            if any(h):
                return h

    def multiplier(self, h):
        g, F = self.g, self.F
        return lambda v: pmulmod(h, v, g, F)


class PrimeSpace(TableSpace):
    """Vectors are lists over F_p; K = F_p[t]/(t^N - a); products through one multiplication of long integers."""

    def __init__(self, F, N, a):
        TableSpace.__init__(self, F, [F.neg[a]] + [0] * (N - 1) + [1])
        self.a = a
        self.fmt = "<%dI" % N
        self.fmt2 = "<%dI" % (2 * N)
        assert N * (F.q - 1) ** 2 < 2 ** 32

    def add(self, v, w):
        p = self.F.q
        return [(x + y) % p for x, y in zip(v, w)]

    def sub(self, v, w):
        p = self.F.q
        return [(x - y) % p for x, y in zip(v, w)]

    def scale(self, a, v):
        p = self.F.q
        return [a * x % p for x in v]

    def dot(self, u, v):
        return sum(x * y for x, y in zip(u, v)) % self.F.q

    def multiplier(self, h):
        N, p, a = self.N, self.F.q, self.a
        H = int.from_bytes(struct.pack(self.fmt, *h), "little")
        fmt, fmt2 = self.fmt, self.fmt2

        def times(v):
            prod = H * int.from_bytes(struct.pack(fmt, *v), "little")
            c = struct.unpack(fmt2, prod.to_bytes(8 * N, "little"))
            return [(c[i] + a * c[i + N]) % p for i in range(N)]
        return times


class BinarySpace:
    """Vectors over F_4 = {0, 1, w, w + 1} are pairs (lo, hi) of integers used as bit sets: entry i is lo_i + w hi_i.
    K = F_4[t]/(t^N - w) with N a power of 3.  A product of two polynomials over F_2 is one multiplication of long
    integers: the bits are first spread W places apart, so that the carries of the integer product cannot collide,
    and the parity of each count is read off at the end."""

    def __init__(self, N):
        self.F, self.N = field(4), N
        self.W = max(2, N.bit_length())                    # 2^W > N: a slot holds any count up to N
        self.gap = "0" * (self.W - 1)
        self.mask = self.spread((1 << (2 * N)) - 1)
        self.full = (1 << N) - 1
        self.calls = 0

    def spread(self, x):
        return int(self.gap.join(bin(x)[2:]), 2)

    def squeeze(self, x):                                  # the bits at the places 0, W, 2W, ...
        return int(bin(x)[2:][::-1][::self.W][::-1], 2)

    def zero(self):
        return (0, 0)

    def is_zero(self, v):
        return v[0] == 0 and v[1] == 0

    def add(self, v, w):
        return (v[0] ^ w[0], v[1] ^ w[1])

    sub = add

    def scale(self, a, v):                                 # a in {0, 1, 2 = w, 3 = w + 1}
        lo, hi = v
        if a == 0:
            return (0, 0)
        if a == 1:
            return (lo, hi)
        if a == 2:
            return (hi, lo ^ hi)
        return (lo ^ hi, lo)

    def dot(self, u, v):
        (ul, uh), (vl, vh) = u, v
        p1 = bin(ul & vl).count("1") & 1
        p2 = bin(uh & vh).count("1") & 1
        p3 = (bin(ul & vh).count("1") ^ bin(uh & vl).count("1")) & 1
        return (p1 ^ p2) | ((p3 ^ p2) << 1)

    def random_vector(self, rnd):
        return (rnd.getrandbits(self.N), rnd.getrandbits(self.N))

    def random_multiplier(self, rnd):
        while True:
            h = self.random_vector(rnd)
            if h != (0, 0):
                return h

    def multiplier(self, h):
        N, mask, spread, squeeze, full = self.N, self.mask, self.spread, self.squeeze, self.full
        hl, hh = spread(h[0]), spread(h[1])
        hs = hl ^ hh

        def times(v):
            vl, vh = spread(v[0]), spread(v[1])
            p1 = squeeze((hl * vl) & mask)                 # lo * lo
            p2 = squeeze((hh * vh) & mask)                 # hi * hi
            p3 = squeeze((hs * (vl ^ vh)) & mask)          # (lo + hi)(lo + hi)
            lo, hi = p1 ^ p2, p3 ^ p1                      # (a + w b)(c + w d) = (ac + bd) + w (ad + bc + bd)
            l0, l1 = lo & full, lo >> N                    # t^N = w:  x0 + w x1  ->  x1 + w (x0 + x1)
            h0, h1 = hi & full, hi >> N
            return (l0 ^ h1, h0 ^ l1 ^ h1)
        return times


def las_vegas_solve(space, apply_A, b, rnd, h=None, max_rounds=40, max_multipliers=200):
    """Solves A x = b for b in the column space of A.  Chooses a multiplier h (unless one is given), works with
    B = A M_h, and keeps  B y + c = b  while c is driven to zero by the minimal polynomials of projected sequences.
    Returns (x, multipliers tried, rounds), or (None, ...) when a GIVEN h fails.  x = h y."""
    F, N = space.F, space.N
    add, mul, neg, inv = F.add, F.mul, F.neg, F.inv
    tried = rounds = 0
    while tried < max_multipliers:
        tried += 1
        hh = h if h is not None else space.random_multiplier(rnd)
        times = space.multiplier(hh)

        def B(v):
            space.calls += 1
            return apply_A(times(v))

        y, c, good = space.zero(), b, True
        for _ in range(max_rounds):
            if space.is_zero(c):
                break
            rounds += 1
            u = space.random_vector(rnd)
            seq, v = [], c
            for i in range(2 * N):
                seq.append(space.dot(u, v))
                if i < 2 * N - 1:
                    v = B(v)
            L, C = berlekamp_massey(seq, F)
            if L == 0:                                     # the projection saw nothing: draw another u
                continue
            if C[L] == 0:                                  # t divides the minimal polynomial: a nilpotent block
                good = False
                break
            # f(z) = z^L + C[1] z^(L-1) + ... + C[L];  normalised to f(0) = 1:  f = 1 + f_1 z + ... + f_L z^L
            iv = inv[C[L]]
            f = [mul[iv][C[L - i]] for i in range(L + 1)]
            w, v = space.zero(), c
            for i in range(1, L + 1):
                if f[i]:
                    w = space.add(w, space.scale(f[i], v))
                if i < L:
                    v = B(v)
            y = space.sub(y, w)                            # B y + c = b is kept:
            c = space.add(c, B(w))                         # c <- f(B) c
        else:
            good = False
        if good and space.is_zero(c):
            return times(y), tried, rounds
        if h is not None:
            return None, tried, rounds
    raise RuntimeError("no multiplier worked")


def frac(x):
    return "%d/%d = %.4f" % (x.numerator, x.denominator, float(x))


# ------------------------------------------------------------ 1. general position
def subspace_basis(n, a, F, kind="random"):
    """a independent vectors of F_q^n: random, or the polynomials of degree < a, or the last a coordinates."""
    if kind == "low":
        return [[int(i == j) for i in range(n)] for j in range(a)]
    if kind == "high":
        return [[int(i == n - 1 - j) for i in range(n)] for j in range(a)]
    while True:
        B = [[rng.randrange(F.q) for _ in range(n)] for _ in range(a)]
        if rank(B, F) == a:
            return B


def all_nonzero(n, q):
    it = itertools.product(range(q), repeat=n)
    next(it)
    return [list(h) for h in it]


def part_1():
    print("1. GENERAL POSITION  (Theorem 23)")
    print("   K = F_q[t]/(g), g irreducible of degree n.  For subspaces C, N of dimensions a, b every nonzero h is tried.")
    print("   bad(h): h C meets N.  Theorem 23: #bad <= (q^a - 1)(q^b - 1)/(q - 1), and the sum over h of")
    print("   q^dim(hC cap N) - 1 equals (q^a - 1)(q^b - 1) exactly.")
    ok_bound = ok_sum = ok_line = ok_slack = True
    pairs = multipliers = 0
    worst = Fraction(0)
    for q, n in ((2, 7), (3, 5), (4, 4), (5, 4), (7, 3), (8, 3), (9, 3)):
        F = field(q)
        g = first_irreducible(n, F)
        hs = all_nonzero(n, q)
        cases = []
        for a in range(1, n):
            for b in range(1, n - a + 1):
                cases.append((a, b, "random", "random"))
        cases += [(1, n - 1, "random", "random"), (n // 2, n - n // 2, "low", "high"), (n // 2, n - n // 2, "low", "low")]
        for a, b, kc, kn in cases:
            C, Nb = subspace_basis(n, a, F, kc), subspace_basis(n, b, F, kn)
            bad = total = 0
            for h in hs:
                hC = [pmulmod(h, c, g, F) for c in C]
                d = a + b - rank(hC + Nb, F)
                if d:
                    bad += 1
                    total += q ** d - 1
            bound = Fraction((q ** a - 1) * (q ** b - 1), q - 1)
            ok_bound &= bad <= bound
            ok_sum &= total == (q ** a - 1) * (q ** b - 1)
            if a == 1:
                ok_line &= bad == q ** b - 1
            ok_slack &= Fraction(bad, len(hs)) < Fraction(q) ** (a + b - n) / (q - 1)
            if a + b == n:
                worst = max(worst, Fraction(bad, len(hs)) * (q - 1))
            pairs += 1
            multipliers += len(hs)
    print("   %d pairs of subspaces over F_2, F_3, F_4, F_5, F_7, F_8, F_9; %d products h C examined" % (pairs, multipliers))
    check(ok_bound, "the number of bad multipliers never exceeds (q^a - 1)(q^b - 1)/(q - 1)")
    check(ok_sum, "the sum of q^dim - 1 over all multipliers equals (q^a - 1)(q^b - 1) exactly")
    check(ok_line, "for a line C the count is exactly q^b - 1, so the bound is attained")
    check(ok_slack, "with a + b <= n the proportion of bad multipliers is below q^(a+b-n)/(q-1)")
    print("   complementary dimensions (a + b = n): the largest observed (q - 1) x fraction was %.4f; Theorem 23 says < 1" % float(worst))
    # irreducibility is needed: for g = t^n the ideal t^(n/2) K is carried to itself by every unit
    F, n = field(3), 4
    g = [0, 0, 0, 0, 1]
    I = [[0, 0, 1, 0], [0, 0, 0, 1]]
    units = [h for h in all_nonzero(n, 3) if h[0]]
    always = all(rank([pmulmod(h, c, g, F) for c in I] + I, F) == 2 for h in units)
    allowed = (3 ** 2 - 1) * (3 ** 2 - 1) // (3 - 1)
    check(always and len(units) > allowed,
          "the modulus must be irreducible: for g = t^4 over F_3 and C = N = t^2 K, all %d units h have h C = C; "
          "Theorem 23 would allow %d" % (len(units), allowed))
    print()


# ------------------------------------------------------------ 2. nilpotent blocks; the universal lower bound
def mult_matrix(h, g, F):
    n = len(g) - 1
    cols = [pmulmod(h, [int(i == j) for i in range(n)], g, F) for j in range(n)]
    return [[cols[j][i] for j in range(n)] for i in range(n)]


def universal(q, n, r):                    # the fraction of pairs (C, N), dim r and n - r, that meet
    num = den = Fraction(1)
    for j in range(1, r + 1):
        num *= 1 - Fraction(1, q ** j)
    for j in range(n - r + 1, n + 1):
        den *= 1 - Fraction(1, q ** j)
    return 1 - num / den


def part_2():
    print("2. NO NILPOTENT BLOCKS  (Corollary 24), AND WHAT NO PRECONDITIONER CAN BEAT  (Proposition 25)")
    print("   A M_h has a nilpotent Jordan block of size > 1 exactly when rank((A M_h)^2) < rank(A).  Every h is tried.")
    ok_right = ok_left = ok_below = True
    matrices = 0
    rows = []
    for q, n in ((2, 8), (3, 6), (4, 5), (5, 4), (7, 3)):
        F = field(q)
        g = first_irreducible(n, F)
        Ms = [mult_matrix(h, g, F) for h in all_nonzero(n, q)]
        tests = []
        for sizes in ([n], [n - 1, 1], [2] * (n // 2), [n // 2, n - n // 2], [3, 2] + [1] * (n - 5) if n >= 5 else [2, 1]):
            P, Q = random_invertible(n, F), random_invertible(n, F)
            tests.append(matmul(matmul(P, jordan_nilpotent(sizes, n), F), Q, F))
            tests.append(jordan_nilpotent(sizes, n))
        for r in range(1, n):
            tests.append(random_of_rank(n, r, F))
        lo = hi = None
        for A in tests:
            r = rank(A, F)
            if r in (0, n):
                continue
            bad_right = sum(rank(matmul(B, B, F), F) < r for B in (matmul(A, M, F) for M in Ms))
            bad_left = sum(rank(matmul(B, B, F), F) < r for B in (matmul(M, A, F) for M in Ms))
            bound = Fraction((q ** r - 1) * (q ** (n - r) - 1), q - 1)
            ok_right &= bad_right <= bound
            ok_left &= bad_left <= bound
            fr = Fraction(max(bad_right, bad_left), len(Ms))
            ok_below &= fr < Fraction(1, q - 1)
            lo = fr if lo is None else min(lo, fr)
            hi = fr if hi is None else max(hi, fr)
            matrices += 1
        rows.append((q, n, len(Ms), float(lo), float(hi), float(universal(q, n, n // 2))))
    print("      q   n   multipliers   smallest and largest failure   1/(q-1)   best possible for any preconditioner (r = n/2)")
    for q, n, m, lo, hi, uni in rows:
        print("     %2d  %2d   %6d        %.4f      %.4f           %.4f     %.4f" % (q, n, m, lo, hi, 1 / (q - 1), uni))
    print("   %d matrices: sums of nilpotent Jordan blocks, the same multiplied by random invertible matrices, random ranks" % matrices)
    check(ok_right, "A M_h: the multipliers that leave a nilpotent block number at most (q^r - 1)(q^(n-r) - 1)/(q - 1)")
    check(ok_left, "M_h A: the same bound")
    check(ok_below, "the failure fraction is below 1/(q - 1) in every case")
    # Proposition 25: for ANY fixed invertible P the average over all matrices of rank r is the same number
    ok_avg = True
    counted = 0
    for q, n in ((2, 3), (2, 4), (3, 3), (4, 2), (5, 2)):
        F = field(q)
        Ps = [[[int(i == j) for j in range(n)] for i in range(n)], random_invertible(n, F),
              mult_matrix([1, 1] + [0] * (n - 2), first_irreducible(n, F), F)]
        fail = [[0] * (n + 1) for _ in Ps]
        tot = [0] * (n + 1)
        for entries in itertools.product(range(q), repeat=n * n):
            A = [list(entries[i * n:(i + 1) * n]) for i in range(n)]
            r = rank(A, F)
            tot[r] += 1
            if 0 < r < n:
                for k, P in enumerate(Ps):
                    B = matmul(A, P, F)
                    fail[k][r] += rank(matmul(B, B, F), F) < r
            counted += 1
        for r in range(1, n):
            for k in range(len(Ps)):
                ok_avg &= Fraction(fail[k][r], tot[r]) == universal(q, n, r)
    print("   all %d matrices of five small sizes, three fixed invertible P each (the identity, a random one, an M_h)" % counted)
    check(ok_avg, "for every fixed P the fraction of rank-r matrices A with a nilpotent block in A P is exactly "
                  "1 - prod_{j<=r}(1 - q^-j) / prod_{n-r<j<=n}(1 - q^-j)")
    # how far is the bound of Corollary 24 from that value?
    rows, ok_ratio = [], True
    for q in (3, 4, 5, 7, 16, 256):
        phi = 1.0
        for j in range(1, 400):
            phi *= 1 - q ** -j
        limit = 1 / ((q - 1) * (1 - phi))
        worst = max(Fraction((q ** r - 1) * (q ** (n - r) - 1), (q - 1) * (q ** n - 1)) / universal(q, n, r)
                    for n in range(2, 41) for r in range(1, n))
        ok_ratio &= float(worst) <= limit + 1e-12
        rows.append((q, float(worst), limit))
    print("   so some A defeats any preconditioner at least that often.  Largest ratio of the bound of Corollary 24 to that")
    print("   value, over all n <= 40 and all ranks, and its limit 1/((q-1)(1 - prod_j (1 - q^-j))):")
    print("     " + ",  ".join("q = %d: %.4f (%.4f)" % x for x in rows))
    check(ok_ratio, "the ratio never exceeds its limit, which is 1.137 for q = 3, 1.070 for q = 4 and tends to 1")
    # why: the ratio is the mean number of common lines of two random subspaces given that they meet; it increases
    # with either dimension.  The number of s-dimensional subspaces meeting a fixed r-dimensional one in dimension j:
    ok_mono = ok_count = True
    for q in (2, 3, 4, 5):
        def gauss(m, j):
            num = den = 1
            for i in range(j):
                num *= q ** (m - i) - 1
                den *= q ** (i + 1) - 1
            return num // den

        def ratio(r, s):
            return Fraction((q ** r - 1) * (q ** s - 1), (q - 1) * (q ** (r + s) - 1)) / universal(q, r + s, r)

        for r in range(1, 13):
            for s in range(1, 13):
                counts = [gauss(r, j) * gauss(s, j) * q ** ((r - j) * (s - j)) for j in range(min(r, s) + 1)]
                total = gauss(r + s, s)
                ok_count &= sum(counts) == total and Fraction(total - counts[0], total) == universal(q, r + s, r)
                ok_count &= all(Fraction(counts[j + 1], counts[j])
                                == q * (1 - Fraction(q) ** (j - r)) * (1 - Fraction(q) ** (j - s)) / (q ** (j + 1) - 1) ** 2
                                for j in range(min(r, s)))
                ok_mono &= ratio(r, s) <= ratio(r + 1, s) and ratio(r, s) <= ratio(r, s + 1)
    check(ok_count, "the count of pairs of subspaces by the dimension of their intersection, and its consecutive "
                    "quotients q(1 - q^(j-r))(1 - q^(j-s))/(q^(j+1) - 1)^2  (r, s <= 12, q = 2, 3, 4, 5)")
    check(ok_mono, "the ratio increases with r and with s = n - r, as the proof in Section 13 says")
    two = [universal(2, n, n // 2) for n in range(2, 61)]
    check(all(x < y for x, y in zip(two, two[1:])) and round(float(two[6]), 3) == 0.674
          and min(n for n in range(2, 61) if two[n - 2] > Fraction(71, 100)) == 18,
          "over F_2 the value for r = n/2 increases with n: 0.674 at n = 8, above 0.71 from n = 18 on")
    print()


# ------------------------------------------------------------ 3. projections of a Krylov sequence
def poly_from_factors(factors, F):
    f = [1]
    for fac in factors:
        out = [0] * (len(f) + len(fac) - 1)
        for i, x in enumerate(f):
            for j, y in enumerate(fac):
                out[i + j] = F.add[out[i + j]][F.mul[x][y]]
        f = out
    return f


def expected_rounds(f, F):
    """Exact expected number of rounds of  f <- gcd(f, eta), eta uniform modulo f, until f = 1."""
    memo = {}

    def E(f):
        f = tuple(f)
        if len(f) == 1:
            return Fraction(0)
        if f in memo:
            return memo[f]
        d = len(f) - 1
        counts = {}
        for eta in itertools.product(range(F.q), repeat=d):
            gg = tuple(pgcd(list(f), list(eta), F)) if any(eta) else f
            counts[gg] = counts.get(gg, 0) + 1
        total = F.q ** d
        stay = Fraction(counts.get(f, 0), total)
        val = (1 + sum(Fraction(c, total) * E(gg) for gg, c in counts.items() if gg != f)) / (1 - stay)
        memo[f] = val
        return val
    return E(f)


def part_3():
    print("3. PROJECTIONS OF A KRYLOV SEQUENCE  (Proposition 2 (4), as used in the proof of Theorem 26)")
    print("   Module F_q[z]/(f), every linear functional l.  The sequence l(1), l(z), l(z^2), ... has minimal polynomial")
    print("   f/gcd(f, eta) for a uniform eta: the degrees found by Berlekamp-Massey must have the same distribution.")
    ok_hist = ok_rounds = True
    functionals = 0
    limit_rows = []
    for q, factors in ((2, [[1, 1], [1, 1], [1, 1, 1], [1, 1, 0, 1]]),             # (z+1)^2 (z^2+z+1) (z^3+z+1)
                       (2, [[1, 1], [1, 1, 1], [1, 1, 0, 1], [1, 0, 1, 1]]),       # four distinct irreducibles
                       (3, [[1, 1], [2, 1], [2, 1], [1, 0, 1]]),                   # (z+1)(z+2)^2(z^2+1)
                       (3, [[1, 1], [2, 1], [2, 2, 1]]),
                       (5, [[1, 1], [2, 1], [3, 1], [4, 1]]),
                       (4, [[1, 1], [2, 1], [3, 1], [2, 1, 1]])):
        F = field(q)
        f = poly_from_factors(factors, F)
        d = len(f) - 1
        basis = []
        v = [1] + [0] * (d - 1)
        for _ in range(2 * d):                 # the coordinates of 1, z, z^2, ... modulo f
            basis.append(v)
            v = pmod([0] + v, f, F)
            v = v + [0] * (d - len(v))
        by_seq, by_gcd = {}, {}
        for l in itertools.product(range(q), repeat=d):
            seq = []
            for vec in basis:
                s = 0
                for x, y in zip(l, vec):
                    if x and y:
                        s = F.add[s][F.mul[x][y]]
                seq.append(s)
            L, _ = berlekamp_massey(seq, F)
            by_seq[L] = by_seq.get(L, 0) + 1
            gg = pgcd(f, list(l), F) if any(l) else f
            dg = d - (len(gg) - 1)
            by_gcd[dg] = by_gcd.get(dg, 0) + 1
            functionals += 1
        ok_hist &= by_seq == by_gcd
        e = expected_rounds(f, F)
        prod = 1.0
        for j in range(1, 200):
            prod *= 1 - q ** -j
        limit = 2 - log(prod)
        ok_rounds &= float(e) <= limit
        limit_rows.append((q, d, float(e), limit))
    check(ok_hist, "the two distributions of degrees agree for six moduli (%d functionals)" % functionals)
    print("   expected number of rounds until the vector is exhausted, exact, against the bound 2 - ln prod_j (1 - q^-j):")
    for q, d, e, lim in limit_rows:
        print("     q = %d, degree %d: %.4f  (bound %.4f)" % (q, d, e, lim))
    check(ok_rounds, "the exact expected number of rounds is below the bound in each case")
    print()


# ------------------------------------------------------------ 4. the solver on small matrices, every multiplier
def small_test_matrices(n, F):
    out = []
    for sizes in ([n], [n - 1, 1], [2] * (n // 2)):
        out.append(("nilpotent, blocks %s" % sizes, jordan_nilpotent(sizes, n)))
    P, Q = random_invertible(n, F), random_invertible(n, F)
    out.append(("nilpotent blocks of size 2 between random invertible matrices",
                matmul(matmul(P, jordan_nilpotent([2] * min(2, n // 2), n), F), Q, F)))
    out.append(("random, rank %d" % (n // 2), random_of_rank(n, n // 2, F)))
    return out


def part_4():
    print("4. THE SOLVER ON SMALL MATRICES, EVERY MULTIPLIER  (Theorem 26 (a))")
    print("   For every nonzero h the solver is run with that h on a right-hand side b = A v.  Claims: an answer, when")
    print("   one is returned, satisfies A x = b; and an answer is returned whenever A M_h has no nilpotent block.")
    ok_answer = ok_good = ok_plain = ok_restart = True
    solves = good_count = 0
    rows = []
    for q, n in ((3, 6), (4, 5), (5, 4), (7, 4)):
        F = field(q)
        g = first_irreducible(n, F)
        space = TableSpace(F, g)
        one = [1] + [0] * (n - 1)
        tried_total = runs = 0
        for name, A in small_test_matrices(n, F):
            r = rank(A, F)
            A2 = matmul(A, A, F)

            def apply_A(v, A=A):
                return matvec(A, v, F)

            for h in all_nonzero(n, q):
                B = matmul(A, mult_matrix(h, g, F), F)
                good = rank(matmul(B, B, F), F) == r
                b = matvec(A, [rng.randrange(q) for _ in range(n)], F)
                x, _, _ = las_vegas_solve(space, apply_A, b, rng, h=h)
                solves += 1
                good_count += good
                if x is not None:
                    ok_answer &= matvec(A, x, F) == b
                elif good:
                    ok_good = False
            if rank(A2, F) < r and not any(any(row) for row in matmul(A2, A2, F)) and name.startswith("nilpotent, blocks"):
                # a nilpotent matrix: without a multiplier (h = 1) no nonzero right-hand side can be solved
                for _ in range(20):
                    b = matvec(A, [rng.randrange(q) for _ in range(n)], F)
                    if any(b):
                        x, _, _ = las_vegas_solve(space, apply_A, b, rng, h=one)
                        ok_plain &= x is None
            for _ in range(40):                        # ordinary use: the solver draws its own multipliers
                b = matvec(A, [rng.randrange(q) for _ in range(n)], F)
                x, tried, _ = las_vegas_solve(space, apply_A, b, rng)
                ok_answer &= matvec(A, x, F) == b
                tried_total += tried
                runs += 1
        rows.append((q, n, tried_total / runs, (q - 1) / (q - 2)))
        ok_restart &= at_most(tried_total - runs, tried_total, 1 / (q - 1))
    print("   %d solves with a prescribed multiplier; in %d of them A M_h had no nilpotent block" % (solves, good_count))
    check(ok_answer, "every answer returned satisfies A x = b")
    check(ok_good, "an answer was returned whenever A M_h had no nilpotent block")
    check(ok_plain, "with h = 1 (no multiplier) a nilpotent matrix defeats the method for every nonzero right-hand side")
    print("   ordinary use, multipliers drawn at random: average number tried per solve, and the bound (q-1)/(q-2)")
    print("     " + ",  ".join("q = %d: %.3f (%.3f)" % (q, avg, bd) for q, n, avg, bd in rows))
    check(ok_restart, "the fraction of rejected multipliers is within the bound 1/(q - 1)")
    # over F_2 itself Theorem 23 gives no bound below 1; this is what happens
    F, n = field(2), 9
    space = TableSpace(F, first_irreducible(n, F))
    tried_total = runs = most = 0
    ok2 = True
    for name, A in small_test_matrices(n, F):

        def apply_A(v, A=A):
            return matvec(A, v, F)

        for _ in range(60):
            b = matvec(A, [rng.randrange(2) for _ in range(n)], F)
            x, tried, _ = las_vegas_solve(space, apply_A, b, rng)
            ok2 &= matvec(A, x, F) == b
            tried_total += tried
            most = max(most, tried)
            runs += 1
    print("   over F_2 itself (n = 9, no bound is claimed): %.2f multipliers per solve on average, at most %d"
          % (tried_total / runs, most))
    check(ok2, "over F_2 the answers are still correct: only the number of multipliers is not controlled")
    print()


# ------------------------------------------------------------ 5. the sampler is exactly uniform
def part_5():
    print("5. THE NULL-SPACE SAMPLER IS EXACTLY UNIFORM  (Theorem 26 (b))")
    print("   w = v - SOLVE(A v).  The random choices of the solver are tied to the right-hand side alone, and then")
    print("   EVERY vector v is fed in: each null vector must come out exactly q^rank times.")
    ok_uniform = ok_null = True
    vectors = 0
    for q, n, kind in ((3, 5, "random"), (3, 5, "nilpotent"), (4, 4, "random"), (5, 3, "random"), (2, 6, "random"),
                       (2, 6, "nilpotent"), (7, 3, "nilpotent")):
        F = field(q)
        g = first_irreducible(n, F)
        space = TableSpace(F, g)
        if kind == "random":
            A = random_of_rank(n, n - 2 if n > 3 else 2, F)
        else:
            P, Q = random_invertible(n, F), random_invertible(n, F)
            A = matmul(matmul(P, jordan_nilpotent([n - 1, 1] if n > 3 else [2, 1], n), F), Q, F)
        r = rank(A, F)

        def apply_A(v, A=A):
            return matvec(A, v, F)

        answers, counts = {}, {}
        for v in itertools.product(range(q), repeat=n):
            b = tuple(matvec(A, list(v), F))
            if b not in answers:
                x, _, _ = las_vegas_solve(space, apply_A, list(b), random.Random("%d %r" % (SEED, b)))
                answers[b] = x
            w = tuple(F.sub[a][c] for a, c in zip(v, answers[b]))
            ok_null &= not any(matvec(A, list(w), F))
            counts[w] = counts.get(w, 0) + 1
            vectors += 1
        ok_uniform &= len(counts) == q ** (n - r) and set(counts.values()) == {q ** r}
    check(ok_null, "every output is in the null space (%d vectors v, seven matrices over F_2, F_3, F_4, F_5, F_7)" % vectors)
    check(ok_uniform, "every null vector is produced exactly q^rank times: the output is uniform, not approximately so")
    print()


# ------------------------------------------------------------ 6. the rank from null-space samples
def part_6():
    print("6. THE RANK FROM NULL-SPACE SAMPLES  (Theorem 26 (c))")
    print("   m = nullity + 4 samples; estimate n - rank(samples).  It never falls below the rank, and it is wrong with")
    print("   probability below q^-4/(q - 1).")
    ok_side = ok_freq = True
    trials = wrong = 0
    bound = 0.0
    for q, n in ((3, 12), (4, 10), (5, 9)):
        F = field(q)
        g = first_irreducible(n, F)
        space = TableSpace(F, g)
        for d in (1, 3):
            A = random_of_rank(n, n - d, F)

            def apply_A(v, A=A):
                return matvec(A, v, F)

            for _ in range(8):
                samples = []
                for _ in range(d + 4):
                    v = space.random_vector(rng)
                    x, _, _ = las_vegas_solve(space, apply_A, apply_A(v), rng)
                    samples.append(space.sub(v, x))
                est = n - rank(samples, F)
                ok_side &= est >= n - d
                wrong += est != n - d
                trials += 1
                bound = max(bound, q ** -4 / (q - 1))
    check(ok_side, "the estimate is never below the rank (%d trials)" % trials)
    check(at_most(wrong, trials, bound), "wrong estimates: %d of %d, within the bound q^-4/(q - 1)" % (wrong, trials))
    print()


# ------------------------------------------------------------ 7. larger instances
def sparse_apply(rows, p, n, N):
    def apply(v):
        out = [0] * N
        for i, row in enumerate(rows):
            s = 0
            for j, a in row:
                s += a * v[j]
            out[i] = s % p
        return out
    return apply


def bit_apply(cols, n):
    mask = (1 << n) - 1

    def plane(x):
        x &= mask
        y = 0
        while x:
            low = x & -x
            y ^= cols[low.bit_length() - 1]
            x ^= low
        return y
    return lambda v: (plane(v[0]), plane(v[1]))


def part_7():
    print("7. LARGER INSTANCES")
    t0 = time.time()
    # (a) F_5, K = F_5[t]/(t^N - 2), N a power of 2
    p, N = 5, (2048 if LARGE else 512)
    F = field(p)
    check(binomial_is_irreducible(N, 2, F) and binomial_is_irreducible(16, 2, F) and is_irreducible([3, 0, 0, 0, 0, 0, 0, 0, 1], F),
          "t^%d - 2 is irreducible over F_5 (Rabin's test; t^8 - 2 also by trial division)" % N)
    space = PrimeSpace(F, N, 2)
    shift = [[] if i == 0 else [(i - 1, 1)] for i in range(N)]
    lower = [[] if i == 0 else sorted({(rng.randrange(i), rng.randrange(1, p)) for _ in range(4)} | {(i - 1, 1)})
             for i in range(N)]
    lower = [list({j: a for j, a in row}.items()) for row in lower]
    dead = set(rng.sample(range(N), 12))
    sieve = [[(j, a) for j, a in {rng.randrange(N): rng.randrange(1, p) for _ in range(6)}.items() if j not in dead]
             for _ in range(N)]
    print("   (a) F_5, n = %d, modulus t^%d - 2.  One call = one product by A and one product in K." % (N, N))
    ok_solve = ok_null = ok_plain = True
    for name, rows, nil in (("the nilpotent Jordan block of size %d" % N, shift, True),
                            ("a sparse strictly triangular matrix (nilpotent)", lower, True),
                            ("a sparse singular matrix, twelve zero columns", sieve, False))[:2 if LARGE else 3]:
        apply_A = sparse_apply(rows, p, N, N)
        space.calls = 0
        v0 = space.random_vector(rng)
        b = apply_A(v0)
        x, tried, rounds = las_vegas_solve(space, apply_A, b, rng)
        ok_solve &= apply_A(x) == b
        nonzero = 0
        for _ in range(2):
            v = space.random_vector(rng)
            xx, t2, r2 = las_vegas_solve(space, apply_A, apply_A(v), rng)
            w = space.sub(v, xx)
            ok_null &= not any(apply_A(w))
            nonzero += any(w)
            tried += t2
            rounds += r2
        if nil:
            xx, _, _ = las_vegas_solve(space, apply_A, b, rng, h=[1] + [0] * (N - 1), max_rounds=3)
            ok_plain &= xx is None
        print("     %-48s 3 solves: %d multipliers, %d rounds, %d calls; %d nonzero null vectors"
              % (name + ":", tried, rounds, space.calls, nonzero))
    check(ok_solve, "A x = b holds for the matrices over F_5")
    check(ok_null, "the sampled vectors are in the null spaces")
    check(ok_plain, "without the multiplier the two nilpotent matrices cannot be solved")
    # (b) a matrix over F_2, through F_4:  K = F_4[t]/(t^N - w), N a power of 3
    N, n = (2187, 2000) if LARGE else (729, 700)
    F4 = field(4)
    check(binomial_is_irreducible(N, 2, F4) and binomial_is_irreducible(27, 2, F4) and is_irreducible([2, 0, 0, 1], F4),
          "t^%d - w is irreducible over F_4 (Rabin's test; t^3 - w also by trial division)" % N)
    bspace = BinarySpace(N)
    # the product in K against the schoolbook product, on a smaller instance of the same family
    small, tab = BinarySpace(27), TableSpace(F4, [2] + [0] * 26 + [1])
    same = True
    for _ in range(40):
        a, b2 = small.random_vector(rng), small.random_vector(rng)
        la = [((a[0] >> i) & 1) | (((a[1] >> i) & 1) << 1) for i in range(27)]
        lb = [((b2[0] >> i) & 1) | (((b2[1] >> i) & 1) << 1) for i in range(27)]
        prod = small.multiplier(a)(b2)
        lp = [((prod[0] >> i) & 1) | (((prod[1] >> i) & 1) << 1) for i in range(27)]
        same &= lp == pmulmod(la, lb, tab.g, F4)
        same &= small.dot(a, b2) == tab.dot(la, lb)
    check(same, "the bit-set arithmetic of F_4[t]/(t^27 - w) agrees with the schoolbook arithmetic (40 products, 40 dot products)")
    tri = [0] * n
    for j in range(n - 1):
        col = 1 << (j + 1)
        for _ in range(5):
            col |= 1 << rng.randrange(j + 1, n)
        tri[j] = col
    dead = set(rng.sample(range(n), 15))
    sv = [0] * n
    for i in range(n):
        for j in set(rng.randrange(n) for _ in range(9)):
            if j not in dead:
                sv[j] |= 1 << i
    print("   (b) a %d x %d matrix over F_2, solved over F_4 with the modulus t^%d - w (the matrix is padded with zeros)."
          % (n, n, N))
    ok_solve = ok_null = ok_plain = True
    for name, cols, nil in (("a sparse strictly triangular matrix (nilpotent)", tri, True),
                            ("a sparse singular matrix, fifteen zero columns", sv, False)):
        apply_A = bit_apply(cols, n)
        bspace.calls = 0
        v0 = (rng.getrandbits(n), 0)
        b = apply_A(v0)
        x, tried, rounds = las_vegas_solve(bspace, apply_A, b, rng)
        ok_solve &= apply_A((x[0], 0))[0] == b[0] and apply_A((x[1], 0))[0] == 0     # over F_2: A x_lo = b, A x_hi = 0
        nonzero = 0
        v = bspace.random_vector(rng)
        xx, t2, r2 = las_vegas_solve(bspace, apply_A, apply_A(v), rng)
        w = bspace.add(v, xx)
        ok_null &= apply_A(w) == (0, 0)
        nonzero += ((w[0] & ((1 << n) - 1)) != 0) + ((w[1] & ((1 << n) - 1)) != 0)
        if nil:
            xx, _, _ = las_vegas_solve(bspace, apply_A, b, rng, h=(1, 0), max_rounds=3)
            ok_plain &= xx is None
        print("     %-48s 2 solves: %d multipliers, %d rounds, %d calls; %d nonzero binary null vectors"
              % (name + ":", tried + t2, rounds + r2, bspace.calls, nonzero))
    check(ok_solve, "A x = b over F_2 for the two binary matrices (the F_2 part of the answer; the w part is a null vector)")
    check(ok_null, "each sample over F_4 gives two null vectors over F_2")
    check(ok_plain, "without the multiplier the nilpotent binary matrix cannot be solved")
    print("   time for this part: %.0f s" % (time.time() - t0))
    print()


# ------------------------------------------------------------ 8. one nonsingular leading block, Toeplitz multipliers
def part_8():
    print("8. ONE NONSINGULAR LEADING BLOCK WITH THE TOEPLITZ MATRICES OF 1991  (Theorem 20; the route when the rank is known)")
    print("   U A L with U unit upper and L unit lower triangular Toeplitz, entries uniform in F_q.  A has rank r.")
    print("   Theorem 20: the leading r x r block is singular with probability at most 2(1 - q^-j)/(q - 1), j = min(r, n - r),")
    print("   whatever n and r.  The degree bound for this one minor is 2r/q, which is above 1 here.")
    n, r, trials = 20, 10, 150
    ok = True
    for q in (5, 7, 13):
        F = field(q)
        far = [[int(j == n - r + i) for j in range(n)] for i in range(n)]            # an identity block in the far corner
        corner = [[0] * n for _ in range(n)]
        for i in range(r):                                                         # an anti-diagonal in the far corner
            corner[i][n - 1 - i] = 1
        tests = (("identity block in the far corner", far), ("anti-diagonal in the far corner", corner),
                 ("random of rank r", random_of_rank(n, r, F)))
        bound = 2 * (1 - q ** -min(r, n - r)) / (q - 1)
        line = []
        for name, A in tests:
            sing = 0
            for _ in range(trials):
                u = [1] + [rng.randrange(q) for _ in range(n - 1)]
                l = [1] + [rng.randrange(q) for _ in range(n - 1)]
                U = [[u[j - i] if j >= i else 0 for j in range(n)] for i in range(r)]       # the first r rows of U
                Lc = [[l[i - j] if i >= j else 0 for j in range(r)] for i in range(n)]      # the first r columns of L
                sing += rank(matmul(matmul(U, A, F), Lc, F), F) < r
            ok &= at_most(sing, trials, bound)
            line.append("%s: %d" % (name, sing))
        print("     q = %2d: singular in %d trials -- %s   (bound %.3f; degree bound 2r/q = %.2f)"
              % (q, trials, ";  ".join(line), bound, 2 * r / q))
    check(ok, "the observed failures are within the bound of Theorem 20 for q = 5, 7, 13 at n = 20, r = 10")
    print()


for part in (part_1, part_2, part_3, part_4, part_5, part_6, part_7, part_8):
    part()
print("%d checks" % CHECKS)
if FAILED:
    print("RESULT: %d CHECKS FAILED" % FAILED)
    sys.exit(1)
print("RESULT: every check of the small-field application passed")
