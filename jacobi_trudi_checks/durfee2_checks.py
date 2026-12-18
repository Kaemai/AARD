#!/usr/bin/env python3
# Checks for Proposition 7 (partitions whose Durfee square has side at most 2) of the paper "Concatenated Hankel blocks over
# finite fields and a conjecture of Blasiak, Dwivedi and Grinberg on Jacobi-Trudi determinants over finite fields".
# Every count is exact.  The tests on random power series use a fixed pseudo-random sequence.
# Usage:  python3 durfee2_checks.py
# Needs gcc and Python 3.8 or later.  jt_count.c and jt_hooks.c beside this file are compiled into a scratch folder (the folder
# named by the environment variable JT_BIN, or a temporary one).
#
# Notation.  lambda = (a+d, a | b+d, b) in Frobenius notation: Durfee square of side 2 and equal differences d.
# rho(q; a, b, d) = q^3 * Pr[ the hook Schur functions (a+d|b), (a|b+d), (a|b) vanish together ], so that
# P(lambda) = 1/q + 1/q^2 - rho/q^3, and P(lambda) <= 1 - prod_{i<=k} (1 - q^-i) if and only if rho >= tau(q, k).
import itertools, os, subprocess, sys, tempfile, time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.environ.get('JT_BIN') or tempfile.mkdtemp(prefix='jt_bin_')
MMAX = {2: 19, 3: 12, 4: 9, 5: 8, 7: 7, 8: 6, 9: 6, 11: 5, 13: 5}      # largest number of variables enumerated, by field size
T0 = time.time()
nchecks = 0
failed = []


def check(ok, what):
    global nchecks
    nchecks += 1
    if not ok:
        failed.append(what)
        print('   FAILED: ' + what, flush=True)


def build():
    os.makedirs(BIN, exist_ok=True)
    for name in ('jt_count', 'jt_hooks'):
        subprocess.run(['gcc', '-O2', '-o', os.path.join(BIN, name), os.path.join(HERE, name + '.c'), '-lm'], check=True, capture_output=True)


def run(prog, *args):
    return subprocess.run([os.path.join(BIN, prog)] + [str(x) for x in args], capture_output=True, text=True, check=True).stdout


def G(q, k):                         # prod_{i=1}^{k} (1 - q^-i)
    r = Fraction(1)
    for i in range(1, k + 1):
        r *= 1 - Fraction(1, q ** i)
    return r


def tau(q, k):                       # P(lambda) <= 1 - G(q, k)  <=>  rho >= tau(q, k)
    return 1 - q ** 3 * (G(q, 2) - G(q, k))


def eps5(q):                         # 1, 0, -1 for q = +-1, 0, +-2 modulo 5
    return 0 if q % 5 == 0 else (1 if q % 5 in (1, 4) else -1)


_rho = {}


def rho(q, a, b, d):
    key = (q, a, b, d)
    if key not in _rho:
        n, c = map(int, run('jt_hooks', q, a, b, d).split())
        _rho[key] = Fraction(c * q ** 3, n)
    return _rho[key]


def frobenius_to_partition(al, be):
    D = len(al)
    lam = [al[i] + i + 1 for i in range(D)]
    conj = [be[j] + j + 1 for j in range(D)]
    for i in range(D + 1, conj[0] + 1):
        lam.append(sum(1 for c in conj if c >= i))
    return tuple(lam)


def coranks(q, lam):                 # law of the corank of the Jacobi-Trudi matrix, by enumeration of h_1, h_2, ...
    out = run('jt_count', q, *lam)
    total = int(out.split('total=')[1].split()[0])
    return [Fraction(int(x), total) for x in out.split('corank:')[1].split()]


_seed = 20261217


def rnd(n):                          # a fixed pseudo-random sequence, so that every run tests the same cases
    global _seed
    _seed = (_seed * 6364136223846793005 + 1442695040888963407) % 2 ** 64
    return (_seed >> 33) % n


def family(a, b, d):                 # the cases of the proof, for a >= b and a - b < d
    if a == b == 0:
        return 'vii'
    if a == b:
        return 'iv' if d == 1 else ('vi' if d == a + 1 else 'v')
    if d != b + 1:
        return 'i'
    return 'ii' if a >= b + 2 else 'iii'


# ---------------------------------------------------------------------------------------------------------------- [1]
def section_reduction():
    print('\n[1] Reduction to hooks: direct count of the coranks of the Jacobi-Trudi matrix against the hook count')
    n = sym = 0
    for q, lmax in ((2, 15), (3, 10)):
        for a in range(8):
            for b in range(8):
                for d in range(1, 8):
                    if a + b + 2 * d + 1 > lmax or b + d + 1 > 8:
                        continue
                    lam = frobenius_to_partition((a + d, a), (b + d, b))
                    c, r = coranks(q, lam), rho(q, a, b, d)
                    n += 1
                    check(c[2] == r / q ** 4 and c[1] + c[2] == Fraction(1, q) + Fraction(1, q * q) - r / q ** 3 and not any(c[3:]),
                          f'P(lambda) = 1/q + 1/q^2 - rho/q^3 for lambda = {lam} over F_{q}')
                    if a < b:
                        sym += 1
                        check(r == rho(q, b, a, d), f'rho({a},{b},{d}) = rho({b},{a},{d}) over F_{q}')
    print(f'   equal differences: {n} partitions over F_2 and F_3, corank law and P(lambda) as predicted; symmetry in (a, b) in {sym} pairs')
    n = 0
    for q, lmax in ((2, 15), (3, 10)):
        law = [Fraction((q * q - 1) * (q * q - q), q ** 4), Fraction((q * q - 1) * (q + 1), q ** 4), Fraction(1, q ** 4)]
        for al in itertools.combinations(range(9), 2):
            for be in itertools.combinations(range(8), 2):
                al2, be2 = al[::-1], be[::-1]
                if al2[0] + be2[0] + 1 > lmax or al2[0] - al2[1] == be2[0] - be2[1]:
                    continue
                n += 1
                check(coranks(q, frobenius_to_partition(al2, be2))[:3] == law, f'uniform law for ({al2} | {be2}) over F_{q}')
    print(f'   unequal differences: {n} partitions over F_2 and F_3, corank law of a uniform 2 x 2 matrix in each')


# ---------------------------------------------------------------------------------------------------------------- [2]
def section_no_overlap():
    print('\n[2] Equal differences d and |a - b| >= d: rho = 1 + (q-1) q^-d if d <= min(a, b), and 1 + (q-1) q^(1-d) otherwise')
    for q, mmax in MMAX.items():
        n = 0
        for a in range(mmax):
            for b in range(a + 1):
                for d in range(1, mmax - a - b):
                    if a - b < d:
                        continue
                    want = 1 + Fraction(q - 1, q ** d) if d <= b else 1 + Fraction(q - 1, q ** (d - 1))
                    n += 1
                    check(rho(q, a, b, d) == want, f'exact value of rho({a},{b},{d}) over F_{q}')
        print(f'   q={q}: {n} cases with at most {mmax} variables, formula exact in each', flush=True)


# ---------------------------------------------------------------------------------------------------------------- [3]
def section_overlap():
    print('\n[3] Equal differences d and |a - b| < d: the lower bounds of the proof, and the bound of the conjecture')
    for q, mmax in MMAX.items():
        x = Fraction(1, q)
        n = 0
        low = None
        above = []
        for a in range(mmax):
            for b in range(a + 1):
                for d in range(1, mmax - a - b):
                    if a - b >= d:
                        continue
                    r, f, k = rho(q, a, b, d), family(a, b, d), b + d + 1
                    n += 1
                    bound = 1 if f == 'iv' else (1 - x if (f in ('i', 'ii', 'vii') or q % 2) else (1 - x) ** 2)
                    check(r >= bound, f'lower bound of case ({f}) for rho({a},{b},{d}) over F_{q}')
                    check(r >= tau(q, k), f'P(lambda) <= u_k for (a,b,d) = ({a},{b},{d}), k = {k}, over F_{q}')
                    if low is None or r - tau(q, k) < low[0]:
                        low = (r - tau(q, k), a, b, d, r)
                    if r < 1:
                        above.append((a, b, d, str(r)))
        print(f'   q={q}: {n} cases with at most {mmax} variables; smallest rho - tau_k = {float(low[0]):.4f} at (a,b,d) = {low[1:4]} (rho = {low[4]}); '
              f'above the Durfee bound u_2 (rho < 1): {len(above)}{" " + str(above[:8]) if above else ""}', flush=True)
    n = 0
    for q in MMAX:
        x = Fraction(1, q)
        exact = {(1, 1, 2): Fraction(q), (2, 1, 2): 2 - 2 * x + x * x, (2, 2, 3): 2 - 2 * x + x * x, (1, 0, 2): 2 - x, (1, 1, 3): Fraction(1),
                 (0, 0, 1): Fraction(q), (0, 0, 2): Fraction(q), (0, 0, 3): Fraction(1), (1, 1, 5): 1 + eps5(q) * (q - 1) * x * x}
        if q % 2 == 0:
            exact.update({(0, 0, 4): Fraction(q), (0, 0, 5): Fraction(1), (0, 0, 6): 2 - x, (0, 0, 7): Fraction(1)})
        for (a, b, d), want in exact.items():
            if q ** (a + b + d + 1) <= 45_000_000:
                n += 1
                check(rho(q, a, b, d) == want, f'exact value of rho({a},{b},{d}) over F_{q}')
    print(f'   {n} exact values: rho(1,1,2) = q, rho(2,1,2) = rho(2,2,3) = 2 - 2/q + 1/q^2, rho(1,0,2) = 2 - 1/q, rho(1,1,3) = 1, '
          f'rho(0,0,d) for small d, and rho(1,1,5) = 1 + eps (q-1)/q^2')


# ---------------------------------------------------------------------------------------------------------------- [4]
def section_seven_parts():
    print('\n[4] The partition (7,3,2,1,1,1,1) = (6,1 | 6,1): P = u_2 - eps (q-1)/q^5, eps = 1, 0, -1 for q = +-1, 0, +-2 mod 5')
    lam = frobenius_to_partition((6, 1), (6, 1))
    check(lam == (7, 3, 2, 1, 1, 1, 1), 'Frobenius coordinates of (7,3,2,1,1,1,1)')
    for q in (2, 3, 4):
        c = coranks(q, lam)
        u2 = 1 - G(q, 2)
        check(c[1] + c[2] == u2 - eps5(q) * Fraction(q - 1, q ** 5), f'P(7,3,2,1,1,1,1) over F_{q}, by direct count')
        print(f'   q={q}: direct count over q^13 sequences: P = {c[1] + c[2]}, u_2 = {u2}, u_7 = {1 - G(q, 7)}', flush=True)
    qs = [q for q in MMAX if q ** 8 <= 45_000_000]
    for q in qs:
        check(Fraction(1, q) + Fraction(1, q * q) - rho(q, 1, 1, 5) / q ** 3 == 1 - G(q, 2) - eps5(q) * Fraction(q - 1, q ** 5), f'P(7,3,2,1,1,1,1) over F_{q}, by the hook count')
    print(f'   hook count: the formula holds for q = {", ".join(str(q) for q in qs)}')
    n = 0
    for p in (2, 3, 5, 7):               # the formula for delta = y - z on the event w = 0, used in the proof
        for _ in range(100):
            H = [1] + [rnd(p) for _ in range(8)]
            H[3] = (H[1] * H[2]) % p     # w = T(1,1) = h_3 - h_1 h_2
            D = series_data(H, 1, 1, 5, p)
            E, h1 = D['E'], H[1]
            E2, E4, E6 = E[2], E[4], E[6]
            want = ((2 * E2 + h1 * h1) * E6 + E4 * E4 - (3 * E2 + 2 * h1 * h1) * E2 * E4 + (E2 + h1 * h1) * E2 ** 3) % p
            n += 1
            check(D['w'] == 0 and E[3] == 0 and (D['y'] - D['z'] - want) % p == 0, f'the formula for delta over F_{p}')
    print(f'   {n} random series with w = 0 over F_2, F_3, F_5, F_7: delta equals the polynomial in h_1, E_2, E_4, E_6 of the proof')


# ---------------------------------------------------------------------------------------------------------------- [5]
def ps_mul(A, B, p, n):
    C = [0] * (n + 1)
    for i, x in enumerate(A):
        if x:
            for j, y in enumerate(B):
                if i + j > n:
                    break
                C[i + j] = (C[i + j] + x * y) % p
    return C


def ps_inv(A, p, n):
    B = [1] + [0] * n
    for m in range(1, n + 1):
        B[m] = (-sum(A[i] * B[m - i] for i in range(1, m + 1))) % p
    return B


def series_data(H, a, b, d, p):
    n = a + b + d + 1
    psi = ps_inv(H, p, n)
    P = H[:a + 1] + [0] * (n - a)
    Q = psi[:b + 1] + [0] * (n - b)

    def hook(x, y):
        return sum(psi[m] * H[x + y + 1 - m] for m in range(y + 1)) % p
    return dict(n=n, P=P, Q=Q, E=ps_mul(P, psi, p, n), F=ps_mul(Q, H, p, n), w=hook(a, b), y=hook(a + d, b), z=hook(a, b + d))


def section_shift():
    print('\n[5] The identities of the proof, on random power series H over F_p (p = 2, 3, 5, 7)')
    n1 = n2 = 0
    for p in (2, 3, 5, 7):
        for a in range(6):
            for b in range(6):
                for d in range(1, 8):
                    for _ in range(4):
                        n = a + b + d + 1
                        H = [1] + [rnd(p) for _ in range(n)]
                        D = series_data(H, a, b, d, p)
                        E, F, P, Q = D['E'], D['F'], D['P'], D['Q']
                        R = ps_mul(P, Q, p, n)
                        ok = not any(E[1:a + 1]) and not any(F[1:b + 1]) and ps_mul(E, F, p, n) == R and not any(R[a + b + 1:])
                        ok = ok and D['w'] == F[a + b + 1] == (-E[a + b + 1]) % p and D['y'] == F[n] and D['z'] == (-E[n]) % p
                        ok = ok and (F[n] + E[n] + sum(E[i] * F[n - i] for i in range(a + 1, a + d + 1))) % p == 0
                        if a >= b:
                            ok = ok and Q == ps_inv(P, p, n)[:b + 1] + [0] * (n - b)
                            ok = ok and all((F[j] - E[j] - R[j]) % p == 0 for j in range(b + 1, min(a, n) + 1))
                            ok = ok and (F[a + 1] - E[a + 1] - R[a + 1] + 2 * E[a + 1]) % p == 0
                            if b >= 1 and a + 2 <= n:
                                ok = ok and (F[a + 2] - E[a + 2] - R[a + 2] + 2 * E[a + 2]) % p == 0
                        n1 += 1
                        check(ok, f'coordinates E, F and R for (a,b,d) = ({a},{b},{d}) over F_{p}')
                        ok = True
                        for j in range(1, min(a, b) + d + 1):
                            if j == d:
                                continue
                            m = n - j
                            if 2 * j < n:                 # the shift H -> H (1 + u t^m)
                                u = 1 + rnd(p - 1)
                                U = [1] + [0] * n
                                U[m] = u
                                D1 = series_data(ps_mul(H, U, p, n), a, b, d, p)
                                c = (F[j] - E[j]) % p
                                ok = ok and D1['P'] == P and D1['Q'] == Q and D1['w'] == D['w'] and (D1['F'][j] - D1['E'][j]) % p == c
                                ok = ok and (D1['y'] - D1['z'] - D['y'] + D['z'] - u * c) % p == 0
                            if p == 2:                    # over F_2: H -> H (1 + t^m), with no condition on 2j
                                U = [1] + [0] * n
                                U[m] = 1
                                D1 = series_data(ps_mul(H, U, p, n), a, b, d, p)
                                c = (F[j] + E[j] + sum(E[n - i * m] for i in range(2, n // m + 1))) % 2
                                ok = ok and D1['P'] == P and D1['Q'] == Q and D1['w'] == D['w'] and (D1['y'] + D1['z'] + D['y'] + D['z'] + c) % 2 == 0
                        n2 += 1
                        check(ok, f'shift identity for (a,b,d) = ({a},{b},{d}) over F_{p}')
    print(f'   {n1} series: E = 1 mod t^(a+1), F = 1 mod t^(b+1), EF = PQ of degree <= a+b, w = F_(a+b+1) = -E_(a+b+1), y = F_n, z = -E_n, '
          f'the product relation, and the formulas for F_j - E_j')
    print(f'   {n2} series: every admissible shift fixes P, Q and w and adds u (F_j - E_j) to y - z; over F_2 also the shifts with 2j >= n')


# ---------------------------------------------------------------------------------------------------------------- [6]
def r_coeffs2(bits, a, b):           # R = P (1/P)_{<=b} over F_2, P = 1 + h_1 t + ... + h_a t^a
    P = [1] + list(bits)
    n = a + b
    g = [1] + [0] * n
    for m in range(1, n + 1):
        g[m] = sum(P[i] * g[m - i] for i in range(1, min(m, a) + 1)) % 2
    R = [0] * (n + 2)
    for i in range(a + 1):
        if P[i]:
            for j in range(b + 1):
                if g[j]:
                    R[i + j] ^= 1
    return R


def section_f2():
    print('\n[6] Over F_2: the three families a = b (d >= 2), a = b (d = a+1) and a = b+1 = d')
    half = Fraction(1, 2)
    tables = {(a, b): [r_coeffs2(bits, a, b) for bits in itertools.product((0, 1), repeat=a)] for a in range(1, 13) for b in (a, a - 1) if b >= 0}

    def pr(a, b, cond):
        t = tables[(a, b)]
        return Fraction(sum(1 for R in t if cond(R)), len(t))
    s5 = {a: pr(a, a, lambda R, a=a: R[a + 1] == 0) for a in range(1, 13)}
    s6 = {a: pr(a, a, lambda R, a=a: R[a + 2] == 0) for a in range(3, 13)}
    s3 = {a: pr(a, a - 1, lambda R, a=a: R[a + 1] == 0) for a in range(3, 13)}
    f = Fraction
    check([s5[a] for a in range(1, 8)] == [f(1, 2), f(1, 2), f(1, 4), f(3, 4), f(1, 2), f(5, 8), f(1, 2)], 'Pr[R_(a+1) = 0], b = a, a = 1..7')
    check([s6[a] for a in range(3, 7)] == [f(3, 4), f(1, 2), f(5, 8), f(1, 2)], 'Pr[R_(a+2) = 0], b = a, a = 3..6')
    check([s3[a] for a in range(3, 8)] == [f(1, 2), f(3, 4), f(1, 2), f(5, 8), f(1, 2)], 'Pr[R_(a+1) = 0], b = a-1, a = 3..7')
    check(pr(4, 4, lambda R: R[5] == 0 and R[6] == 0) == f(3, 8) and pr(4, 4, lambda R: R[5] == 0 and R[6] == 1) == f(3, 8)
          and pr(4, 4, lambda R: R[5] == 0 and R[7] == 0) == f(1, 2), 'the joint values for a = b = 4')
    check(pr(3, 3, lambda R: R[5] == 0 and R[6] == 0) == f(1, 2), 'the joint value for a = b = 3')
    check(pr(4, 3, lambda R: R[5] == 0 and R[6] == 1) == f(5, 16), 'the joint value for a = 4, b = 3')
    for a in range(4, 13):
        check(s5[a] <= half + f(1, 2 ** (a // 4 + 1)), f'tail bound for Pr[R_(a+1) = 0], b = a = {a}')
    for a in range(3, 13):
        check(s6[a] <= half + f(1, 2 ** (max(1, (a + 1) // 4) + 1)), f'tail bound for Pr[R_(a+2) = 0], b = a = {a}')
        check(s3[a] <= half + f(1, 2 ** (max(1, a // 4) + 1)), f'tail bound for Pr[R_(a+1) = 0], b = a - 1, a = {a}')
    print('   values for small a and the bounds 1/2 + 2^-(r+1) for a <= 12: as stated in the proof')
    # the inequalities of the proof: rho >= 1 - Pr[...] >= tau_k
    check(f(3, 8) >= tau(2, 6), '3/8 >= tau_6')
    for a in range(1, 13):
        if a != 4:
            check(1 - s5[a] >= tau(2, a + (3 if a == 1 else 2) + 1), f'case (v), a = {a}')
    check(half >= tau(2, 7), 'case (v), a = 4')
    for a in range(3, 13):
        check((half if a == 3 else 1 - s6[a]) >= tau(2, 2 * a + 2), f'case (vi), a = {a}')
        check((f(11, 16) if a == 4 else 1 - s3[a]) >= tau(2, 2 * a), f'case (iii), a = {a}')
    # the lemma itself, with every index it allows: rho >= 1 - Pr[R_j = [2j = n] for all j in J]
    n = m = 0
    worst = None
    cases = [(a, a, d) for a in range(1, 13) for d in range(2, 2 * a + 9) if d != a + 1] + [(a, a, a + 1) for a in range(3, 13)] + [(a, a - 1, a) for a in range(3, 13)]
    for a, b, d in cases:
        nn = a + b + d + 1
        J = [j for j in range(a + 1, min(2 * a, b + d) + 1) if j != d]
        beta = pr(a, b, lambda R: all(R[j] == (1 if 2 * j == nn else 0) for j in J))
        k = b + d + 1
        n += 1
        check(1 - beta >= tau(2, k), f'1 - beta >= tau_k for (a,b,d) = ({a},{b},{d})')
        if worst is None or 1 - beta - tau(2, k) < worst[0]:
            worst = (1 - beta - tau(2, k), a, b, d, 1 - beta)
        if nn <= MMAX[2]:
            m += 1
            check(rho(2, a, b, d) >= 1 - beta, f'rho >= 1 - beta for (a,b,d) = ({a},{b},{d})')
    print(f'   {n} cases with a <= 12: the bound 1 - beta of the lemma is at least tau_k (smallest margin {float(worst[0]):.4f} at (a,b,d) = {worst[1:4]}, '
          f'bound {worst[4]}); in the {m} cases with at most {MMAX[2]} variables, rho is at least the bound')


# ---------------------------------------------------------------------------------------------------------------- [7]
def gf_tables(q):                    # F_2, F_4 = F_2[x]/(x^2+x+1), F_8 = F_2[x]/(x^3+x+1)
    deg, mod = {2: (1, 3), 4: (2, 7), 8: (3, 11)}[q]
    mul = [[0] * q for _ in range(q)]
    for x in range(q):
        for y in range(q):
            r = 0
            for i in range(deg):
                if (y >> i) & 1:
                    r ^= x << i
            for i in range(2 * deg - 2, deg - 1, -1):
                if (r >> i) & 1:
                    r ^= mod << (i - deg)
            mul[x][y] = r
    return mul


def section_even():
    print('\n[7] Fields of even order: Pr[R_j = 0] <= 2/q - 1/q^2 for the three coefficients used in the proof')
    for q, amax in ((2, 10), (4, 5), (8, 4)):
        mul = gf_tables(q)
        bound = Fraction(2, q) - Fraction(1, q * q)
        n = 0
        for a in range(1, amax + 1):
            cnt = {('a', a + 1): 0, ('a', a + 2): 0, ('a-1', a + 1): 0}
            for hs in itertools.product(range(q), repeat=a):
                P = [1] + list(hs)
                g = [1] + [0] * (2 * a)
                for mm in range(1, 2 * a + 1):
                    s = 0
                    for i in range(1, min(mm, a) + 1):
                        s ^= mul[P[i]][g[mm - i]]
                    g[mm] = s
                for name, b in (('a', a), ('a-1', a - 1)):
                    for j in ((a + 1, a + 2) if name == 'a' else (a + 1,)):
                        s = 0
                        for i in range(max(0, j - b), min(a, j) + 1):
                            s ^= mul[P[i]][g[j - i]]
                        if j <= a + b and s == 0:
                            cnt[(name, j)] += 1
            tot = q ** a
            check(Fraction(cnt[('a', a + 1)], tot) <= bound, f'Pr[R_(a+1) = 0] for b = a = {a} over F_{q}')
            n += 1
            if a >= 3:
                check(Fraction(cnt[('a', a + 2)], tot) <= bound, f'Pr[R_(a+2) = 0] for b = a = {a} over F_{q}')
                check(Fraction(cnt[('a-1', a + 1)], tot) <= bound, f'Pr[R_(a+1) = 0] for b = a - 1, a = {a} over F_{q}')
                n += 2
        print(f'   q={q}: {n} probabilities with a <= {amax}, each at most {bound}', flush=True)


if __name__ == '__main__':
    build()
    gccv = subprocess.run(['gcc', '--version'], capture_output=True, text=True).stdout.splitlines()[0]
    print(f'durfee2_checks.py; Python {sys.version.split()[0]}; {gccv}; {os.cpu_count()} processors')
    for section in (section_reduction, section_no_overlap, section_overlap, section_seven_parts, section_shift, section_f2, section_even):
        t = time.time()
        section()
        print(f'   [{time.time() - t:.0f} s]', flush=True)
    print(f'\n{nchecks} checks, {len(failed)} failed, {time.time() - T0:.0f} s')
    for what in failed:
        print('FAILED: ' + what)
    sys.exit(1 if failed else 0)
