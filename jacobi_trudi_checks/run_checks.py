#!/usr/bin/env python3
# Checks for the paper "Concatenated Hankel blocks over finite fields and a conjecture of Blasiak, Dwivedi and Grinberg
# on Jacobi-Trudi determinants over finite fields".  Every count is exact; nothing is sampled unless the line says so.
# Usage:  python3 run_checks.py [--long]
# Needs gcc and Python 3.8 or later.  The C programs beside this file are compiled into a scratch folder (the folder named by
# the environment variable JT_BIN, or a temporary one).
import itertools, math, os, subprocess, sys, tempfile, time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
LONG = '--long' in sys.argv
BIN = os.environ.get('JT_BIN') or tempfile.mkdtemp(prefix='jt_bin_')
QS = (2, 3, 4, 5, 7, 8, 9, 11, 13)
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
    omp = False
    for name in ('bh', 'jt_count', 'jt_dual', 'jt_patterns', 'jt_moebius'):
        src, out = os.path.join(HERE, name + '.c'), os.path.join(BIN, name)
        if name == 'jt_moebius' and subprocess.run(['gcc', '-O2', '-fopenmp', '-o', out, src, '-lm'], capture_output=True).returncode == 0:
            omp = True
            continue
        subprocess.run(['gcc', '-O2', '-o', out, src, '-lm'], check=True, capture_output=True)
    return omp


def run(prog, *args):
    return subprocess.run([os.path.join(BIN, prog)] + [str(a) for a in args], capture_output=True, text=True, check=True).stdout


def law(q, b):                       # prod_{j=1}^{b} (1 - q^-j): the probability that a uniform b x b matrix is nonsingular
    r = Fraction(1)
    for j in range(1, b + 1):
        r *= 1 - Fraction(1, q ** j)
    return r


_seed = 20261217


def rnd(n):                          # a fixed pseudo-random sequence, so that every run tests the same cases
    global _seed
    _seed = (_seed * 6364136223846793005 + 1442695040888963407) % 2 ** 64
    return (_seed >> 33) % n


def compositions(k):
    if k == 0:
        yield ()
        return
    for first in range(1, k + 1):
        for rest in compositions(k - first):
            yield (first,) + rest


# ---------------------------------------------------------------------------------------------------------------- [1]
def section_theorem1():
    print('\n[1] Theorem 1, the block-Hankel law: exact count of nonsingular matrices against prod_{j<=b} (1 - q^-j)')
    limit = 4_000_000 if LONG else 1_200_000
    cases = bad = over = overbad = 0
    per_q = {}
    for q, kmax in ((2, 6), (3, 5), (4, 4), (5, 4)):
        for k in range(1, kmax + 1):
            for w in compositions(k):
                b = len(w)
                seen = set()
                for mode in ('none', 'full', 'mixed'):
                    if mode == 'none':
                        t = (0,) * b
                    elif mode == 'full':
                        t = tuple(x - 1 for x in w)
                    else:
                        t = tuple(rnd(x) for x in w)
                    if mode != 'none' and sum(t) == 0:
                        continue
                    vals = tuple(rnd(q) for _ in range(sum(t)))
                    free = sum(k + w[r] - 1 - t[r] for r in range(b))
                    if (t, vals) in seen or q ** free > limit:
                        continue
                    seen.add((t, vals))
                    out = run('bh', q, k, b, *w, *t, *vals).split()
                    ns, total = int(out[0]), int(out[1])
                    ok = Fraction(ns, total) == law(q, b)
                    cases += 1
                    bad += not ok
                    per_q[q] = per_q.get(q, 0) + 1
                    check(ok, f'block-Hankel law, q={q} k={k} widths={w} prefix lengths={t} values={vals}: {ns} of {total}')
                t = (w[0],) + (0,) * (b - 1)            # a prefix one longer than the theorem permits, in the first block
                free = sum(k + w[r] - 1 - t[r] for r in range(b))
                if q ** free <= limit:
                    for _ in range(2):
                        vals = tuple(rnd(q) for _ in range(sum(t)))
                        out = run('bh', q, k, b, *w, *t, *vals).split()
                        over += 1
                        overbad += Fraction(int(out[0]), int(out[1])) != law(q, b)
    print('   cases by field size: ' + ', '.join(f'F_{q}: {n}' for q, n in sorted(per_q.items())))
    print(f'   {cases} cases (every composition of k within the size limit; prefixes empty, of full permitted length, and of random length; '
          f'prescribed values random); disagreements: {bad}')
    print(f'   with a prefix of length w_1 in the first block, one more than permitted, the law fails in {overbad} of {over} cases')
    check(overbad > 0, 'the bound on the prefix length was expected to matter')


# ---------------------------------------------------------------------------------------------------------------- [2]
def is_simple(q, n, imgs):
    # imgs: the images of e_1..e_d in F_q^n (q prime); the domain W is spanned by e_1..e_d.
    # Simple: no nonzero subspace U of W with T(U) inside U.  Equivalent: every nonzero u in W leaves W within d steps.
    d = len(imgs)
    for u in itertools.product(range(q), repeat=d):
        if not any(u):
            continue
        v = u + (0,) * (n - d)
        stays = True
        for _ in range(d):
            v = tuple(sum(v[i] * imgs[i][c] for i in range(d)) % q for c in range(n))
            if any(v[d:]):
                stays = False
                break
        if stays:
            return False
    return True


def section_lemma():
    print('\n[2] The Lemma of Section 3 (Lemma 2.10 of Arora, Ram and Venkateswarlu): simple extensions, by brute force')
    for q, n, dmax in ((2, 3, 1), (2, 4, 2), (3, 3, 1)) + (((2, 5, 2),) if LONG else ()):
        vecs = list(itertools.product(range(q), repeat=n))
        for d in range(0, dmax + 1):
            nsimple = 0
            counts = set()
            for imgs in itertools.product(vecs, repeat=d):
                if not is_simple(q, n, imgs):
                    continue
                nsimple += 1
                counts.add(sum(1 for x in vecs if is_simple(q, n, imgs + (x,))))
            formula_maps = 1
            for i in range(1, d + 1):
                formula_maps *= q ** n - q ** i
            check(counts == {q ** n - q ** (d + 1)} and nsimple == formula_maps, f'extension lemma q={q} N={n} d={d}: {sorted(counts)}')
            print(f'   q={q} N={n} d={d}: {nsimple} simple maps on a d-dimensional domain (formula {formula_maps}); each has '
                  f'{sorted(counts)} simple extensions; q^N - q^(d+1) = {q ** n - q ** (d + 1)}')


# ---------------------------------------------------------------------------------------------------------------- [3]
def coranks(q, lam):
    return [int(x) for x in run('jt_count', q, *lam).split('corank:')[1].split()]


def psing(q, lam):
    c = coranks(q, lam)
    return Fraction(sum(c[1:]), sum(c))


def conjugate(lam):
    return tuple(sum(1 for x in lam if x > j) for j in range(lam[0]))


def section_staircases():
    print('\n[3] Theorem 2 and Corollary 3: shifted staircases (p + (k-1)n, ..., p + n, p) with k >= n + 1, by direct enumeration')
    limit = 3_000_000 if LONG else 600_000
    outward = inward = conj = 0
    shown = []
    for q in (2, 3, 4, 5):
        for n in (1, 2, 3):
            for k in range(n + 1, 8):
                for p in range(1, n + 4):
                    lam = tuple(p + (k - 1 - i) * n for i in range(k))
                    if q ** (lam[0] + k - 1) > limit:
                        continue
                    P = psing(q, lam)
                    if p > n:
                        outward += 1
                        check(P == 1 - law(q, n + 1), f'outward staircase {lam} over F_{q}: {P}')
                        if len(shown) < 400:
                            shown.append((q, lam))
                        if lam[0] <= 8:        # the conjugate partition has lam[0] parts and the same number of variables
                            conj += 1
                            check(psing(q, conjugate(lam)) == P, f'conjugate of {lam} over F_{q}')
                    else:
                        inward += 1
                        check(P == 1 - law(q, n), f'inward staircase {lam} over F_{q}: {P}')
    byq = {}
    for q, lam in shown:
        byq.setdefault(q, []).append(lam)
    print(f'   outward-shifted (p > n): {outward} cases, each equal to 1 - prod_(j<=n+1) (1 - q^-j)')
    for q in sorted(byq):
        print(f'      F_{q}: ' + ' '.join('(' + ','.join(map(str, l)) + ')' for l in byq[q]))
    print(f'   their conjugates (Corollary 3): {conj} cases, each with the same probability')
    print(f'   inward-shifted (p <= n): {inward} cases, each equal to 1 - prod_(j<=n) (1 - q^-j), the theorem of Blasiak, Dwivedi and Grinberg')


# ---------------------------------------------------------------------------------------------------------------- [4]
def section_counterexample():
    print('\n[4] The partition (6,3,3,2,1): the bound with the Durfee side 3 in place of the number of parts 5 fails')
    lam = (6, 3, 3, 2, 1)
    for q in (2, 3, 4, 5) + ((7,) if LONG else ()):
        c = coranks(q, lam)
        P = Fraction(sum(c[1:]), sum(c))
        u3, u5 = 1 - law(q, 3), 1 - law(q, 5)
        check(P == Fraction(1, q) + Fraction(1, q ** 2) - Fraction(1, q ** 4), f'(6,3,3,2,1) over F_{q}: {P}')
        check(P - u3 == Fraction(1, q ** 5) - Fraction(1, q ** 6) and P < u5, f'(6,3,3,2,1) over F_{q} against the two bounds')
        print(f'   F_{q}: numbers of h by corank 0, 1, 2, 3: {c[0]}, {c[1]}, {c[2]}, {c[3]} of {sum(c)}; P = {P} = 1/q + 1/q^2 - 1/q^4; '
              f'bound with 3: {u3}; bound with 5: {u5}')
        if q == 2:
            check(c == [320, 616, 84, 4, 0, 0], 'corank distribution of (6,3,3,2,1) over F_2')
    print('   P minus the bound with the Durfee side 3, by the second method, for the three partitions with five parts that are above')
    print('   that bound at some field size of the table:')
    eps = (0, 1, -1, -1, 1)                  # 1, 0, -1 for q = +-1, 0, +-2 modulo 5
    for p, form, name in (('41221', lambda q: Fraction(q - 1, q ** 6), '(q-1)/q^6'),
                          ('23113', lambda q: Fraction(eps[q % 5] * (q - 1), q ** 7), 'e(q-1)/q^7'),
                          ('32412', lambda q: Fraction(eps[q % 5] * (q - 1) ** 2, q ** 8), 'e(q-1)^2/q^8')):
        code = sum((int(ch) - 1) * 5 ** i for i, ch in enumerate(p))
        vals = []
        for q in QS:
            f = [line for line in run('jt_moebius', q, 5, 1, code).splitlines() if line.startswith('PAT ')][0].split()
            ex = Fraction(int(f[4]), q ** int(f[2])) - (1 - law(q, 3))
            check(f[1] == p and int(f[3]) == 3 and ex == form(q), f'pattern {p} over F_{q}: {ex}')
            vals.append(f'q={q}: {ex}')
        print('   (' + ','.join(map(str, rep(tuple(int(ch) for ch in p)))) + '): ' + '; '.join(vals) + f'   [= {name} in each case]')
    print('   here e = 1, 0, -1 according as q is congruent to +-1, 0, +-2 modulo 5')


# ---------------------------------------------------------------------------------------------------------------- [5]
def pats(text):
    d = {}
    for line in text.splitlines():
        if line.startswith('PAT '):
            _, p, L, D, s = line.split()
            d[p] = (int(L), int(D), int(s))
    return d


def rep(pt):                         # the representative partition of a pattern
    k = len(pt)
    lam = [0] * k
    lam[k - 1] = pt[k - 1]
    for i in range(k - 2, -1, -1):
        lam[i] = lam[i + 1] + pt[i] - 1
    return tuple(lam)


def pattern(lam):
    k = len(lam)
    return tuple(min(lam[i] - lam[i + 1] + 1, k) for i in range(k - 1)) + (min(lam[-1], k),)


def durfee_hooks(lam):               # the Durfee side D, and whether the D^2 hook lengths of the Durfee square are distinct
    k = len(lam)
    conj = conjugate(lam)
    D = sum(1 for i in range(k) if lam[i] >= i + 1)
    hooks = [lam[i] - (j + 1) + conj[j] - (i + 1) + 1 for i in range(D) for j in range(D)]
    return D, len(set(hooks)) == len(hooks)


def gauss(n, d, q):
    num = den = 1
    for i in range(d):
        num *= q ** (n - i) - 1
        den *= q ** (i + 1) - 1
    return num // den


MOEB = {}


def moebius(q, k):
    if (q, k) not in MOEB:
        t = time.time()
        out = run('jt_moebius', q, k, 1)
        MOEB[(q, k)] = (pats(out), out.splitlines()[-1], time.time() - t)
    return MOEB[(q, k)]


def section_patterns():
    print('\n[5] Conjecture A for every partition with k parts, pattern by pattern (Proposition 5).  Second method: Moebius inversion')
    print('    over the subspaces of the kernel (jt_moebius).  First method: enumeration of the variables (jt_patterns), where it is feasible.')
    enum_cases = [(q, 2) for q in QS] + [(q, 3) for q in QS if LONG or q <= 9] + [(2, 4), (3, 4)] + ([(4, 4), (2, 5)] if LONG else [])
    moeb_cases = [(q, k) for k in (2, 3, 4) for q in QS] + [(2, 5), (3, 5), (4, 5), (2, 6)]
    if LONG:
        moeb_cases += [(5, 5), (7, 5), (8, 5), (9, 5), (3, 6)]
    table = {}
    low_d = [0]
    for q, k in sorted(moeb_cases, key=lambda x: (x[1], x[0])):
        M, last, secs = moebius(q, k)
        check(len(M) == k ** k, f'number of patterns q={q} k={k}')
        nsub = int(last.split(' subspaces')[0].split()[-1])
        check(nsub == sum(gauss(k, d, q) for d in range(k + 1)), f'number of subspaces q={q} k={k}')
        uk = 1 - law(q, k)
        viol_k, viol_d, eq_k, a28, stair = [], [], 0, 0, 0
        closest = (Fraction(0), '')
        for p, (L, D, s) in M.items():
            P = Fraction(s, q ** L)
            pt = tuple(int(ch) for ch in p)
            lam = rep(pt)
            if P > uk:
                viol_k.append(p)
            elif P == uk:
                eq_k += 1
            elif P / uk > closest[0]:
                closest = (P / uk, p)
            D2, distinct = durfee_hooks(lam)
            check(D2 == D, f'Durfee side of pattern {p}')
            if P > 1 - law(q, D):
                viol_d.append(p)
            if distinct:                     # known answer: distinct hook lengths in the Durfee square give 1 - prod_(j<=D)
                a28 += 1
                check(P == 1 - law(q, D), f'distinct hook lengths, pattern {p} over F_{q}: {P}')
            if k >= 2 and len(set(pt[:-1])) == 1 and pt[0] >= 2:    # known answer: a shifted staircase with n = pt[0] - 1 <= k - 1
                n = pt[0] - 1
                stair += 1
                check(P == 1 - law(q, n + 1 if pt[-1] > n else n), f'staircase pattern {p} over F_{q}: {P}')
        check(not viol_k, f'Conjecture A fails for q={q} k={k}: patterns {viol_k}')
        top = str(k) * k                      # equality for the pattern (k, ..., k) only
        check(eq_k == 1 and Fraction(M[top][2], q ** M[top][0]) == uk, f'equality with the bound, q={q} k={k}')
        # the largest value below the bound is the value for one repeated index (Proposition 6 with l = 1)
        one = uk - Fraction((q - 1) * math.prod(q ** i - 1 for i in range(1, k - 1)), q ** (k * (k + 1) // 2))
        check(closest[0] * uk == one, f'largest value below the bound, q={q} k={k}')
        low_d[0] += sum(1 for p in viol_d if M[p][1] <= 2)
        if k == 3:                            # the 27 patterns with three parts take five values
            u2, u3 = 1 - law(q, 2), 1 - law(q, 3)
            five = {Fraction(1, q), u2, Fraction(q ** 3 + q ** 2 - 2 * q + 1, q ** 4), u3 - Fraction((q - 1) ** 2, q ** 6), u3}
            check({Fraction(s, q ** L) for L, D, s in M.values()} == five, f'the five values for three parts over F_{q}')
        both = ''
        if (q, k) in enum_cases:
            t = time.time()
            E = pats(run('jt_patterns', q, k, 1))
            check(E == M, f'the two methods differ for q={q} k={k}')
            both = f'; enumeration agrees on every pattern ({time.time() - t:.0f} s)' if E == M else '; ENUMERATION DIFFERS'
        table[(k, q)] = (len(viol_k), (q, k) in enum_cases)
        print(f'   k={k} q={q}: {len(M)} patterns, {nsub} subspaces, {secs:.1f} s; above the bound with k: {len(viol_k)}; equal to it: {eq_k}; '
              f'largest ratio below it: {float(closest[0]):.6f} (pattern {closest[1]}); above the bound with the Durfee side: {len(viol_d)}'
              + (' (patterns ' + ' '.join(sorted(viol_d)[:12]) + (' ...' if len(viol_d) > 12 else '') + '; their Durfee sides: '
                 + ', '.join(f'{d} in {n}' for d, n in sorted({d: sum(1 for p in viol_d if M[p][1] == d) for d in {M[p][1] for p in viol_d}}.items())) + ')' if viol_d else '')
              + f'; known answers checked: {a28} with distinct hook lengths, {stair} staircases' + both, flush=True)
    print('   in every case: equality with the bound for the pattern (k,...,k) only; the largest value below the bound is')
    print('   u_k - (q-1) prod_(i<=k-2) (q^i - 1) / q^(k(k+1)/2), the value for one repeated index (Proposition 6), u_k being the bound;')
    print('   for k = 3 the 27 patterns take the five values 1/q, u_2, (q^3+q^2-2q+1)/q^4, u_3 - (q-1)^2/q^6 and u_3')
    print(f'   patterns with Durfee side 1 or 2 above the bound with the Durfee side, over all cases: {low_d[0]}')
    print('   summary (k: field sizes with no pattern above the bound; * = confirmed by both methods)')
    for k in sorted({k for k, _ in table}):
        print(f'      k={k}: ' + ', '.join(f'{q}{"*" if table[(k, q)][1] else ""}' for kk, q in sorted(table) if kk == k and table[(kk, q)][0] == 0))


# ---------------------------------------------------------------------------------------------------------------- [6]
def section_pattern_lemma():
    print('\n[6] Proposition 5: partitions with the same pattern have the same corank distribution (direct enumeration of both)')
    cases = 0
    for q, k in ((2, 3), (3, 3), (2, 4)) + (((4, 3), (3, 4)) if LONG else ()):
        for pt in itertools.product(range(1, k + 1), repeat=k):
            lam = rep(pt)
            base = None
            for pos in range(k):
                if pt[pos] != k:
                    continue
                for s in (1, 2):             # widen the gap below part pos (or raise every part when pos is the last part) by s
                    lam2 = tuple(x + s if i <= pos else x for i, x in enumerate(lam))
                    if q ** (lam2[0] + k - 1) > 300_000 or pattern(lam2) != pt:
                        continue
                    if base is None:
                        c = coranks(q, lam)
                        base = [Fraction(x, sum(c)) for x in c]
                    c2 = coranks(q, lam2)
                    cases += 1
                    check([Fraction(x, sum(c2)) for x in c2] == base, f'pattern {pt}: {lam} and {lam2} over F_{q}')
    print(f'   {cases} pairs of partitions with equal patterns and different sizes: equal distributions in every pair')


# ---------------------------------------------------------------------------------------------------------------- [7]
def section_dual():
    print('\n[7] Proposition 6: the dual-rank identity, for every pattern with all indices positive (last entry k)')
    print('    R = P[det J != 0] / prod_(j<=k) (1 - q^-j) = sum over B in D of (-1)^rank(B) / prod_(j=k-rank(B)+1..k) (q^j - 1)')
    cases = [(2, 2), (3, 2), (2, 3), (3, 3), (4, 3), (5, 3), (7, 3), (2, 4), (3, 4), (2, 5)]
    if LONG:
        cases += [(8, 3), (9, 3), (11, 3), (13, 3), (4, 4), (5, 4)]
    for q, k in sorted(cases, key=lambda x: (x[1], x[0])):
        M = moebius(q, k)[0]
        n = ncond = nsmall = ncovered = 0
        lmax = 0
        pi = [1]
        for r in range(1, k + 1):
            pi.append(pi[-1] * (q ** (k - r + 1) - 1))
        for line in run('jt_dual', q, k).splitlines():
            f = line.split()
            p, L, l = f[1], int(f[2]), int(f[3])
            if f[4] == 'SKIPPED':
                continue
            N = [int(x) for x in f[4:]]
            n += 1
            lmax = max(lmax, l)
            R = sum(Fraction((-1) ** r * N[r], pi[r]) for r in range(k + 1))
            Pns = 1 - Fraction(M[p][2], q ** L)
            check(M[p][0] == L and Pns == R * law(q, k), f'dual-rank identity, pattern {p} over F_{q}')
            check(N[0] == 1 and N[1] == 0 and sum(N) == q ** l, f'rank counts of the dual, pattern {p} over F_{q}')
            check(k < 2 or N[2] >= (q - 1) * l, f'rank-two count, pattern {p} over F_{q}')
            cond = q ** (k - 2) * N[2] >= q ** l - 1
            ncond += cond
            if l <= k - 1:
                nsmall += 1
                check(cond, f'the condition with l <= k - 1, pattern {p} over F_{q}')
            if cond:
                check(R >= 1, f'the condition holds but the bound fails, pattern {p} over F_{q}')
        print(f'   k={k} q={q}: {n} patterns, identity exact in each; no element of rank one; largest dim D = {lmax}; '
              f'condition q^(k-2) N_2 >= q^l - 1 holds in {ncond}; l <= k - 1 in {nsmall} of them', flush=True)


if __name__ == '__main__':
    omp = build()
    gccv = subprocess.run(['gcc', '--version'], capture_output=True, text=True).stdout.splitlines()[0]
    print(f'run_checks.py{" --long" if LONG else ""}; Python {sys.version.split()[0]}; {gccv}; OpenMP {"on" if omp else "off"}; {os.cpu_count()} processors')
    for section in (section_theorem1, section_lemma, section_staircases, section_counterexample, section_patterns, section_pattern_lemma, section_dual):
        t = time.time()
        section()
        print(f'   [{time.time() - t:.0f} s]', flush=True)
    print(f'\n{nchecks} checks, {len(failed)} failed, {time.time() - T0:.0f} s')
    for what in failed:
        print('FAILED: ' + what)
    sys.exit(1 if failed else 0)
