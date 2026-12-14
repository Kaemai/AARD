#!/usr/bin/env python3
"""Checks for sections 5 to 7 of the proof.  Plain Python 3, no packages.

    python3 verify_toeplitz_structure.py           (about ten seconds)
    python3 verify_toeplitz_structure.py --long    (adds larger exhaustive counts; about two minutes)

Notation as in the proof: F = F_p, seed t in F^(m+k-1), S[i][j] = t[i+j], inputs u_1..u_d of length m read
as polynomials, D_k = rank of the shifts x^i u_l (i < k), defect r_k = k d - D_k.

 A  Proposition 2: r_k is the dimension of the relation space, and every relation is a linear equation
    among the output symbols that holds for every seed (all seeds enumerated).
 B  Theorem 3 (pairs): r_k = max(0, k - e), e = max deg(u_i / gcd).  Every pair, exhaustively.
 C  Theorem 4 (any d): r_k = sum_i max(0, k - mu_i) with d - 1 indices mu_i that add up to e.
 D  Theorem 5: inputs x^((l-1)k) give outputs that are disjoint blocks of the seed; a jointly uniform
    tuple exists exactly when k d <= m + k - 1.
 E  Proposition 6 (pairs) and Theorem 8 (any d): the number of jointly uniform tuples, counted
    exhaustively.
 F  Theorem 7: the bound on the share of bad tuples, and the two counts its proof uses.
 G  Theorem 9: the same rule for cyclic and negacyclic matrices, against enumeration of every seed.
 H  The proof of Theorem 8: the two published counts of Bender, Coley, Robbins and Rumsey (J. Combin.
    Theory Ser. A 59 (1992) 1-11, Theorems 1 and 2), for every subspace and every dimension sequence in
    small spaces, and the transfer step that turns each of them into the count of Theorem 8.
"""
import itertools
import random
import sys
from collections import Counter
from fractions import Fraction

LONG = '--long' in sys.argv


# ---------------------------------------------------------------- linear algebra and polynomials mod p
def rank_mod_p(rows, p):
    rows = [list(r) for r in rows]
    if not rows:
        return 0
    rank = 0
    for col in range(len(rows[0])):
        piv = next((r for r in range(rank, len(rows)) if rows[r][col]), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv = pow(rows[rank][col], p - 2, p)
        if inv != 1:
            rows[rank] = [x * inv % p for x in rows[rank]]
        for r in range(len(rows)):
            if r != rank and rows[r][col]:
                f = rows[r][col]
                rows[r] = [(a - f * b) % p for a, b in zip(rows[r], rows[rank])]
        rank += 1
    return rank


def left_kernel_mod_p(rows, p):
    """Basis of {c : sum_r c[r] * rows[r] = 0}."""
    nr, nc = len(rows), len(rows[0])
    aug = [list(rows[r]) + [1 if j == r else 0 for j in range(nr)] for r in range(nr)]
    rank = 0
    for col in range(nc):
        piv = next((r for r in range(rank, nr) if aug[r][col]), None)
        if piv is None:
            continue
        aug[rank], aug[piv] = aug[piv], aug[rank]
        inv = pow(aug[rank][col], p - 2, p)
        aug[rank] = [x * inv % p for x in aug[rank]]
        for r in range(nr):
            if r != rank and aug[r][col]:
                f = aug[r][col]
                aug[r] = [(a - f * b) % p for a, b in zip(aug[r], aug[rank])]
        rank += 1
    return [row[nc:] for row in aug[rank:]]


def deg(a):
    for i in range(len(a) - 1, -1, -1):
        if a[i]:
            return i
    return -1


def poly_rem(a, b, p):
    a = list(a)
    db = deg(b)
    inv = pow(b[db], p - 2, p)
    for i in range(deg(a), db - 1, -1):
        c = a[i] * inv % p
        if c:
            for j in range(db + 1):
                a[i - db + j] = (a[i - db + j] - c * b[j]) % p
    return a


def poly_gcd(a, b, p):
    a, b = list(a), list(b)
    while deg(b) >= 0:
        a, b = b, poly_rem(a, b, p)
    return a


def gcd_of(us, p):
    g = [0]
    for u in us:
        g = poly_gcd(g, u, p) if deg(g) >= 0 else list(u)
    return g


def reduced_height(us, p):
    """e = max deg(u_l / g), g the gcd of the inputs; None if all inputs are zero."""
    g = gcd_of(us, p)
    if deg(g) < 0:
        return None
    return max(deg(u) for u in us) - deg(g)


def poly_mul_trunc(a, b, m, p):
    out = [0] * m
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y and i + j < m:
                    out[i + j] = (out[i + j] + x * y) % p
    return out


def shift_rows(us, k):
    return [[0] * i + list(u) + [0] * (k - 1 - i) for u in us for i in range(k)]


def defect(us, k, p):
    return k * len(us) - rank_mod_p(shift_rows(us, k), p) if k else 0


def hankel_apply(t, u, k, p):
    return tuple(sum(t[i + j] * u[j] for j in range(len(u))) % p for i in range(k))


def rand_tuple(rng, p, m, d):
    return [tuple(rng.randrange(p) for _ in range(m)) for _ in range(d)]


def gaussian_binomial(n, d, q):
    if d < 0 or d > n:
        return 0
    num = den = 1
    for i in range(d):
        num *= q ** (n - i) - 1
        den *= q ** (i + 1) - 1
    return num // den


def subspaces(p, m, d):
    """All d-dimensional subspaces of F_p^m, each once, as reduced echelon bases."""
    for piv in itertools.combinations(range(m), d):
        free = [(i, c) for i in range(d) for c in range(piv[i] + 1, m) if c not in piv]
        base = [[0] * m for _ in range(d)]
        for i, c in enumerate(piv):
            base[i][c] = 1
        for vals in itertools.product(range(p), repeat=len(free)):
            rows = [r[:] for r in base]
            for (i, c), v in zip(free, vals):
                rows[i][c] = v
            yield rows


# ---------------------------------------------------------------- the checks
def check_A(rng):
    cases = bad = 0
    for p, m, k, d in [(2, 4, 2, 2), (2, 5, 3, 2), (2, 4, 2, 3), (3, 3, 2, 2), (3, 3, 2, 3), (5, 3, 2, 2)]:
        for case in range(25):
            us = rand_tuple(rng, p, m, d)
            if case % 3 == 0:                                   # plant a common factor now and then
                c = tuple(rng.randrange(p) for _ in range(m - 1))
                us[0] = (0,) + c
                us[1] = tuple((a + b) % p for a, b in zip((0,) + c, c + (0,)))
            rels = left_kernel_mod_p(shift_rows(us, k), p)      # coefficients of the f_l, input by input
            outputs = set()
            holds = True
            for t in itertools.product(range(p), repeat=m + k - 1):
                y = [s for u in us for s in hankel_apply(t, u, k, p)]
                outputs.add(tuple(y))
                holds &= all(sum(a * b for a, b in zip(rel, y)) % p == 0 for rel in rels)
            cases += 1
            bad += not (holds and len(outputs) == p ** (k * d - len(rels)))
    return 'A  relations are equations among the outputs under every seed, and count the defect: %d cases, mismatches: %d' % (cases, bad), bad


def check_B():
    pairs = bad = 0
    for p, m in [(2, 3), (2, 4), (2, 5), (3, 3), (5, 2)] + ([(3, 4), (2, 6)] if LONG else []):
        inputs = list(itertools.product(range(p), repeat=m))
        for u1 in inputs:
            for u2 in inputs:
                e = reduced_height([u1, u2], p)
                pairs += 1
                for k in range(1, m + 2):
                    want = 2 * k if e is None else max(0, k - e)
                    bad += defect([u1, u2], k, p) != want
    return 'B  pairs: defect = max(0, k - e) for every pair and every k up to m + 1: %d pairs, mismatches: %d' % (pairs, bad), bad


def check_C(rng):
    cases = bad = 0
    for p, m, d in [(2, 6, 2), (2, 6, 3), (2, 7, 3), (2, 6, 4), (3, 5, 3), (3, 4, 4), (5, 4, 3)]:
        for case in range(40):
            us = rand_tuple(rng, p, m, d)
            if case % 4 == 1:                                   # structured: multiples of one polynomial
                c = [rng.randrange(p) for _ in range(m - 2)] + [0, 0]
                us = [tuple(c)] + [tuple(poly_mul_trunc(c, [rng.randrange(p) for _ in range(3)], m, p)) for _ in range(d - 1)]
            if case % 4 == 2:                                   # structured: one input is the sum of two others
                us[-1] = tuple((a + b) % p for a, b in zip(us[0], us[1 % d]))
            e = reduced_height(us, p)
            if e is None:
                continue
            K = m + 3
            r = [defect(us, k, p) for k in range(K + 2)]
            mus = [0] * (r[1] - r[0])                           # indices equal to 0
            convex = True
            for k in range(1, K + 1):
                second = r[k + 1] - 2 * r[k] + r[k - 1]         # number of indices equal to k
                convex &= second >= 0
                mus += [k] * max(second, 0)
            ok = (convex and len(mus) == d - 1 and sum(mus) == e
                  and all(r[k] == sum(max(0, k - mu) for mu in mus) for k in range(K + 2)))
            cases += 1
            bad += not ok
    return 'C  any d: d - 1 indices that add up to e reproduce the defect for every k: %d tuples, mismatches: %d' % (cases, bad), bad


def check_D(rng):
    cases = bad = 0
    for p in (2, 3, 5):
        for m in range(1, 10):
            for k in range(1, 6):
                for d in range(1, 6):
                    n = m + k - 1
                    if k * d <= n:
                        us = [tuple(1 if j == l * k else 0 for j in range(m)) for l in range(d)]
                        ok = rank_mod_p(shift_rows(us, k), p) == k * d
                        for _ in range(3):                      # the outputs are blocks of the seed
                            t = tuple(rng.randrange(p) for _ in range(n))
                            ok &= all(hankel_apply(t, us[l], k, p) == t[l * k:(l + 1) * k] for l in range(d))
                    else:                                       # no tuple can work: the rank is at most n
                        us = rand_tuple(rng, p, m, d)
                        ok = rank_mod_p(shift_rows(us, k), p) <= n < k * d
                    cases += 1
                    bad += not ok
    return 'D  a jointly uniform tuple exists exactly when k d <= m + k - 1: %d parameter sets, mismatches: %d' % (cases, bad), bad


def check_E():
    bad = 0
    pair_sets = [(2, 3, 1), (2, 3, 2), (2, 4, 2), (2, 4, 3), (2, 5, 2), (2, 5, 3), (2, 5, 4), (2, 5, 5), (3, 3, 2), (3, 4, 2), (3, 4, 3), (5, 3, 2)]
    for p, m, k in pair_sets:                                   # Proposition 6, every pair
        inputs = list(itertools.product(range(p), repeat=m))
        good = sum(defect([u1, u2], k, p) == 0 for u1 in inputs for u2 in inputs)
        want = (p ** m - p ** k) * (p ** m - p ** (k - 1)) if k <= m - 1 else 0
        bad += good != want
    sets = [(2, 5, 2, 3), (2, 6, 2, 3), (2, 7, 2, 3), (2, 7, 3, 3), (2, 8, 2, 3), (2, 8, 3, 3), (3, 5, 2, 3), (3, 6, 2, 3),
            (5, 5, 2, 3), (2, 7, 2, 4), (2, 6, 2, 4), (3, 4, 2, 3), (2, 6, 1, 3)]
    if LONG:
        sets += [(2, 8, 2, 4), (3, 7, 3, 3), (2, 9, 4, 3), (2, 9, 3, 3), (3, 7, 2, 4)]
    total = 0
    for p, m, k, d in sets:                                     # Theorem 8, every d-dimensional subspace
        free = sum(rank_mod_p(shift_rows(rows, k), p) == k * d for rows in subspaces(p, m, d))
        want = p ** (d * (d - 1) * (k - 1)) * gaussian_binomial(m - (d - 1) * (k - 1), d, p)
        bad += free != want
        total += gaussian_binomial(m, d, p)
    return ('E  count of jointly uniform tuples: pairs, %d parameter sets (Proposition 6); '
            'd = 3 and 4, %d parameter sets, %d subspaces (Theorem 8); mismatches: %d' % (len(pair_sets), len(sets), total, bad)), bad


def check_F():
    bad = 0
    n_prim = n_bound = 0
    for p, d, J in [(2, 2, 3), (2, 3, 2), (3, 2, 2), (3, 3, 1), (2, 4, 1)]:
        counts = Counter()
        for f in itertools.product(itertools.product(range(p), repeat=J + 1), repeat=d):
            if not any(any(c) for c in f) or deg(gcd_of(f, p)) != 0:
                continue                                        # keep the primitive tuples: gcd 1
            j = max(deg(c) for c in f)
            counts[j] += 1
            for m in range(max(j, 1), j + 3):                   # solutions u of degree < m of f.u = 0
                bad += defect(f, m, p) != (d - 1) * m - j
            n_prim += 1
        for j in range(J + 1):
            want = p ** d - 1 if j == 0 else (p ** d - 1) * (p ** d - p) * p ** (d * (j - 1))
            bad += counts[j] != want
    for p, m, k, d in [(2, 4, 2, 2), (2, 5, 3, 2), (3, 4, 2, 2), (2, 5, 2, 3), (2, 6, 2, 3), (3, 3, 1, 3), (2, 4, 1, 4), (2, 5, 1, 3)]:
        inputs = list(itertools.product(range(p), repeat=m))
        badshare = Fraction(sum(defect(us, k, p) > 0 for us in itertools.product(inputs, repeat=d)), p ** (m * d))
        bound = Fraction(p ** d - 1, p - 1) * Fraction(p) ** ((d - 1) * (k - 1) - m)
        n_bound += 1
        bad += not badshare <= bound
    return ('F  primitive relations: %d tuples have q^((d-1)m - j) solutions and the stated count; '
            'share of bad tuples within the bound in %d exhaustive cases; mismatches: %d' % (n_prim, n_bound, bad)), bad


def check_G(rng):
    """Cyclic (sign +1) and negacyclic (sign -1) matrices: S[i][j] = t(x^(i+j)) in F[x]/(x^N - sign)."""
    cases = bad = 0
    for p, N, k, d, sign in [(2, 5, 2, 2, 1), (2, 6, 3, 2, 1), (2, 6, 2, 3, 1), (3, 4, 2, 2, 1), (3, 4, 2, 2, -1), (5, 3, 2, 2, -1),
                             (3, 4, 3, 1, 1), (2, 6, 4, 1, 1), (5, 4, 3, 1, -1)]:
        def mul(a, b):
            out = [0] * N
            for i, x in enumerate(a):
                if x:
                    for j, y in enumerate(b):
                        if y:
                            s = i + j
                            out[s % N] = (out[s % N] + (sign if s >= N else 1) * x * y) % p
            return out
        for case in range(20):
            us = rand_tuple(rng, p, N, d)
            if case % 3 == 0:                                   # multiples of 1 + x, which often divides x^N -+ 1
                us = [tuple(mul(u, [1, 1] + [0] * (N - 2))) for u in us]
            relations = 0                                       # by trying every tuple of polynomials of degree below k
            for fs in itertools.product(range(p), repeat=k * d):
                acc = [0] * N
                for l in range(d):
                    prod = mul(list(fs[l * k:(l + 1) * k]) + [0] * (N - k), us[l])
                    acc = [(a + b) % p for a, b in zip(acc, prod)]
                relations += not any(acc)
            outs = Counter()                                    # by trying every seed
            for t in itertools.product(range(p), repeat=N):
                y = []
                for u in us:
                    for i in range(k):
                        y.append(sum((sign if i + j >= N else 1) * t[(i + j) % N] * u[j] for j in range(N)) % p)
                outs[tuple(y)] += 1
            ok = len(outs) * relations == p ** (k * d) and len(set(outs.values())) == 1
            if d == 1 and sign == 1:                            # R01 proposal T14: defect read off gcd(u, x^N - 1)
                xn1 = [(-1) % p] + [0] * (N - 1) + [1]
                g = poly_gcd(xn1, list(us[0]) + [0], p) if any(us[0]) else xn1
                ok &= relations == p ** max(0, k - (N - deg(g)))
            cases += 1
            bad += not ok
    return 'G  cyclic and negacyclic matrices: outputs uniform on p^(kd) / (number of relations) points: %d cases, mismatches: %d' % (cases, bad), bad


def check_H():
    """Dimension sequences under x on F[x]/(x^n) (a shift operator) and on F[x]/(f), f irreducible (a simple
    operator), for every subspace; then the two transfer identities used for Theorem 8."""
    def mulx(v, f):                                             # multiply by x modulo x^n + f[n-1] x^(n-1) + ... + f[0]
        top, w = v[-1], [0] + list(v[:-1])
        return [(a - top * b) % p for a, b in zip(w, f)] if top else w

    def sequence(rows, f):
        seq, cur, span, prev = [], [list(r) for r in rows], [], 0
        while True:
            span = span + cur
            r = rank_mod_p(span, p)
            if r == prev:
                return tuple(seq)
            seq.append(r - prev)
            prev = r
            cur = [mulx(v, f) for v in cur]

    def irreducible(f):                                         # no monic divisor of degree 1 .. n/2
        full = list(f) + [1]
        return all(any(poly_rem(full, list(low) + [1], p))
                   for dg in range(1, len(f) // 2 + 1) for low in itertools.product(range(p), repeat=dg))

    def bcrr(j, n, simple):                                     # Theorem 1 (shift) or Theorem 2 (simple) of the 1992 paper
        if sum(j) > n or (simple and sum(j) != n):
            return 0
        out = 1
        for a, b in zip(j, j[1:]):
            out *= p ** (b * (b - 1) if simple else b * b) * gaussian_binomial(a, b, p)
        return out * (p ** n - 1) // (p ** j[0] - 1) if simple else out

    spaces = seqs = transfers = bad = 0
    cases = {(2, 5): [1, 0, 1, 0, 0], (2, 6): [1, 1, 0, 0, 0, 0], (3, 4): [2, 1, 0, 0], (3, 5): [1, 2, 0, 0, 0], (5, 3): [2, 3, 0]}
    if LONG:
        cases.update({(2, 7): [1, 1, 0, 0, 0, 0, 0], (5, 4): [2, 0, 1, 0]})
    for (p, n), f in sorted(cases.items()):
        bad += not irreducible(f)
        for d in range(1, n + 1):
            shift, simple = Counter(), Counter()
            for rows in subspaces(p, n, d):
                shift[sequence(rows, [0] * n)] += 1
                simple[sequence(rows, f)] += 1
                spaces += 1
            for found, is_simple in ((shift, False), (simple, True)):
                for j, c in found.items():
                    seqs += 1
                    bad += c != bcrr(j, n, is_simple)
            for k in range(1, n // d + 1):                      # k-free subspaces, and those of degree below m
                m = n - k + 1
                free_shift = sum(c for j, c in shift.items() if j[:k] == (d,) * k)
                free_simple = sum(c for j, c in simple.items() if j[:k] == (d,) * k)
                in_p = sum(rank_mod_p(shift_rows(rows, k), p) == k * d for rows in subspaces(p, m, d)) if m >= d else 0
                ok = (in_p == p ** (d * (d - 1) * (k - 1)) * gaussian_binomial(m - (d - 1) * (k - 1), d, p)
                      and free_shift == p ** ((k - 1) * d * d) * gaussian_binomial(n - (k - 1) * d, d, p)
                      and free_shift == in_p * p ** ((k - 1) * d)
                      and free_simple * (p ** (n - (k - 1) * d) - 1) == in_p * (p ** n - 1))
                transfers += 1
                bad += not ok
    return ('H  proof of Theorem 8: the 1992 formulas for shift and simple operators agree with enumeration for %d '
            'dimension sequences (%d subspaces), and both transfer identities hold in %d cases; mismatches: %d'
            % (seqs, spaces, transfers, bad)), bad


def main():
    seed = next((int(a) for a in sys.argv[1:] if a.isdigit()), 2026)
    rng = random.Random(seed)
    total = 0
    for check in (lambda: check_A(rng), check_B, lambda: check_C(rng), lambda: check_D(rng), check_E, check_F, lambda: check_G(rng), check_H):
        line, bad = check()
        print(line)
        sys.stdout.flush()
        total += bad
    print('RESULT: every claim confirmed' if not total else 'RESULT: %d MISMATCHES' % total)
    return 1 if total else 0


if __name__ == '__main__':
    sys.exit(main())
