#!/usr/bin/env python3
"""Independent check of the Toeplitz (Hankel) seed-reuse rule.  Plain Python 3, no packages.

    python3 verify_toeplitz.py          (a few seconds)
    python3 verify_toeplitz.py 12345    (another random seed for the test cases)

Setting.  p prime, seed t uniform on F_p^(m+k-1), S the k x m matrix S[i][j] = t[i+j].
Inputs u_1..u_d in F_p^m, read as polynomials u(x) = u[0] + u[1] x + ... of degree < m.

Claims tested, each against brute-force enumeration of EVERY seed:
 (i)   (S u_1, ..., S u_d) is uniform on a set of p^D points, D = rank of the k*d shifts
       x^i * u_l (i < k); its statistical distance from uniform is exactly 1 - p^(D - k*d).
 (ii)  D = k*d  exactly when no polynomials f_1..f_d of degree < k, not all zero,
       satisfy f_1 u_1 + ... + f_d u_d = 0   (relations found by trying every f).
 (iii) h(x) = S x + c with c uniform: the values at x_0..x_d are jointly uniform exactly
       when the differences u_l = x_l - x_0 have D = k*d.
 (iv)  u_2 = x * u_1 (shift by one place): S u_2 is S u_1 shifted by one place for every
       seed, and the distance from uniform is 1 - p^(1-k).
The enumeration never uses the rank formula, and the rank routine never sees a seed.
"""
import itertools
import random
import sys
from collections import Counter
from fractions import Fraction


def hankel_apply(t, u, k, p):
    return tuple(sum(t[i + j] * u[j] for j in range(len(u))) % p for i in range(k))


def rank_mod_p(rows, p):
    rows = [list(r) for r in rows]
    rank = 0
    for col in range(len(rows[0])):
        piv = next((r for r in range(rank, len(rows)) if rows[r][col]), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv = pow(rows[rank][col], p - 2, p)
        rows[rank] = [x * inv % p for x in rows[rank]]
        for r in range(len(rows)):
            if r != rank and rows[r][col]:
                f = rows[r][col]
                rows[r] = [(a - f * b) % p for a, b in zip(rows[r], rows[rank])]
        rank += 1
    return rank


def predicted_D(us, k, m, p):
    """Rank of the shifts x^i * u_l, each a vector of length m + k - 1."""
    return rank_mod_p([[0] * i + list(u) + [0] * (k - 1 - i) for u in us for i in range(k)], p)


def enumerated_law(us, k, m, p):
    """Counts of the joint output over all p^(m+k-1) seeds."""
    return Counter(tuple(hankel_apply(t, u, k, p) for u in us)
                   for t in itertools.product(range(p), repeat=m + k - 1))


def distance_from_uniform(counts, total, points):
    d = sum(abs(Fraction(c, total) - Fraction(1, points)) for c in counts.values())
    d += Fraction(points - len(counts), points)            # outputs that never occur
    return d / 2


def has_relation(us, k, m, p):
    """Brute force: is there (f_1..f_d) != 0, deg f_l < k, with sum f_l * u_l = 0 ?"""
    d = len(us)
    for fs in itertools.product(range(p), repeat=k * d):
        if not any(fs):
            continue
        acc = [0] * (m + k - 1)
        for l in range(d):
            for i in range(k):
                c = fs[l * k + i]
                if c:
                    for j in range(m):
                        acc[i + j] = (acc[i + j] + c * us[l][j]) % p
        if not any(acc):
            return True
    return False


def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 2026)
    fails = 0
    full = deficient = 0
    settings = [(2, 4, 2, 2), (2, 5, 2, 2), (2, 5, 3, 2), (2, 6, 2, 3), (3, 3, 2, 2), (3, 4, 2, 2), (5, 3, 2, 2)]
    for p, m, k, d in settings:                            # (i) and (ii)
        for case in range(40):
            us = [tuple(rng.randrange(p) for _ in range(m)) for _ in range(d)]
            if case % 4 == 0 and d >= 2:                   # plant a related input now and then
                us[1] = tuple((a + b) % p for a, b in zip((0,) + us[0][:-1], us[0]))
            D = predicted_D(us, k, m, p)
            counts = enumerated_law(us, k, m, p)
            total = p ** (m + k - 1)
            ok = (len(counts) == p ** D and len(set(counts.values())) == 1
                  and distance_from_uniform(counts, total, p ** (k * d)) == 1 - Fraction(p) ** (D - k * d)
                  and (D == k * d) == (not has_relation(us, k, m, p)))
            fails += not ok
            full += D == k * d
            deficient += D < k * d
    print('(i), (ii): %d cases over F_2, F_3, F_5; %d jointly uniform, %d not; mismatches: %d'
          % (full + deficient, full, deficient, fails))

    n3 = bad3 = 0
    for p, m, k, d in [(2, 3, 2, 2), (2, 4, 2, 1), (3, 2, 2, 1), (3, 3, 1, 2)]:     # (iii)
        for _ in range(25):
            xs = [tuple(rng.randrange(p) for _ in range(m)) for _ in range(d + 1)]
            us = [tuple((a - b) % p for a, b in zip(x, xs[0])) for x in xs[1:]]
            counts = Counter(tuple(tuple((s + ci) % p for s, ci in zip(hankel_apply(t, x, k, p), c)) for x in xs)
                             for t in itertools.product(range(p), repeat=m + k - 1)
                             for c in itertools.product(range(p), repeat=k))
            uniform = len(counts) == p ** (k * (d + 1)) and len(set(counts.values())) == 1
            n3 += 1
            bad3 += uniform != (predicted_D(us, k, m, p) == k * d)
    print('(iii): %d tuples of inputs to h(x) = S x + c; mismatches: %d' % (n3, bad3))

    n4 = bad4 = 0
    for p, m, k in [(2, 5, 2), (2, 5, 3), (3, 4, 2), (3, 4, 3), (5, 3, 2)]:           # (iv)
        for _ in range(20):
            u1 = tuple(rng.randrange(p) for _ in range(m - 1)) + (0,)
            if not any(u1):
                continue
            u2 = (0,) + u1[:-1]
            shifted = all(hankel_apply(t, u2, k, p)[:-1] == hankel_apply(t, u1, k, p)[1:]
                          for t in itertools.product(range(p), repeat=m + k - 1))
            dist = distance_from_uniform(enumerated_law([u1, u2], k, m, p), p ** (m + k - 1), p ** (2 * k))
            n4 += 1
            bad4 += not (shifted and dist == 1 - Fraction(p) ** (1 - k))
    print('(iv): %d shifted pairs; mismatches: %d' % (n4, bad4))

    # the example on the summary page: p = 2, m = 3, k = 2, u1 = 1 + x, u2 = x + x^2
    ex = enumerated_law([(1, 1, 0), (0, 1, 1)], 2, 3, 2)
    print('page example: %d of 16 output pairs occur, distance %s' % (len(ex), distance_from_uniform(ex, 16, 16)))
    bad = fails + bad3 + bad4 + (len(ex) != 8)
    print('RESULT: every claim confirmed' if not bad else 'RESULT: %d MISMATCHES' % bad)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
