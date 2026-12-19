"""Validation of the formulas behind Theorems 8 and 9 against exact counts.  Standalone; needs four_parts_all_q.py beside it.

For each field size q and each pattern, every plane and hyperplane V of F_q^k (k = 3, 4) is listed in reduced echelon form and
dim(A V) is found by elimination over F_q, with tables for F_4, F_8 and F_9.  From these counts the script computes the plane sum,
the hyperplane sum and the exact probabilities, and compares them with the formulas of four_parts_all_q.py:
  hyperplane sum (exact), A2 (exact), the probability for the first three columns (exact), the proved family of planes with D = 3
  (must not exceed A3), the lower bound for 1 - P (must not exceed the exact value), the bound of the conjecture, and for k = 3
  the six values of Theorem 8.
Usage: python3 -I four_parts_validate.py [largest q, default 13]
"""
import itertools, sys, os, time
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import four_parts_all_q as F

FIELDS = [(2, 1, [0, 1]), (3, 1, [0, 1]), (2, 2, [1, 1, 1]), (5, 1, [0, 1]), (7, 1, [0, 1]), (2, 3, [1, 1, 0, 1]), (3, 2, [1, 0, 1]),
          (11, 1, [0, 1]), (13, 1, [0, 1])]
def make_gf(p, k, modpoly):
    q = p**k
    def dig(x): return [(x // p**i) % p for i in range(k)]
    def und(d): return sum(v * p**i for i, v in enumerate(d))
    ADD = [[und([(a + b) % p for a, b in zip(dig(x), dig(y))]) for y in range(q)] for x in range(q)]
    NEG = [und([(-a) % p for a in dig(x)]) for x in range(q)]
    def mul(x, y):
        a, b = dig(x), dig(y); pr = [0] * (2 * k - 1)
        for i in range(k):
            for j in range(k): pr[i + j] = (pr[i + j] + a[i] * b[j]) % p
        for d in range(2 * k - 2, k - 1, -1):
            c = pr[d]
            if c:
                for i in range(k + 1): pr[d - k + i] = (pr[d - k + i] - c * modpoly[i]) % p
        return und(pr[:k])
    MUL = [[mul(x, y) for y in range(q)] for x in range(q)]
    INV = [0] * q
    for x in range(1, q):
        for y in range(1, q):
            if MUL[x][y] == 1: INV[x] = y
    return q, ADD, NEG, MUL, INV
def rank_gf(rows, ADD, NEG, MUL, INV):
    rows = [r[:] for r in rows]; rk = 0
    for col in range(len(rows[0])):
        piv = None
        for i in range(rk, len(rows)):
            if rows[i][col]: piv = i; break
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        pr = rows[rk]; iv = INV[pr[col]]
        for i in range(rk + 1, len(rows)):
            r = rows[i]
            if r[col]:
                Mf = MUL[NEG[MUL[r[col]][iv]]]
                rows[i] = [ADD[x][Mf[y]] for x, y in zip(r, pr)]
        rk += 1
        if rk == len(rows): break
    return rk
def rref_spaces(q, dim, nv):
    for piv in itertools.combinations(range(nv), dim):
        free = [(i, j) for i in range(dim) for j in range(piv[i] + 1, nv) if j not in piv]
        for vals in itertools.product(range(q), repeat=len(free)):
            B = [[0] * nv for _ in range(dim)]
            for i in range(dim): B[i][piv[i]] = 1
            for (i, j), v in zip(free, vals): B[i][j] = v
            yield B
def lev(a, q): return sum(Fr(c) * Fr(q)**e for e, c in a.items())
def gb(n, k, q):
    num = den = 1
    for i in range(k): num *= q**(n - i) - 1; den *= q**(i + 1) - 1
    return num // den
def dimAV(B, pos, nv, gf):
    width = pos[-1] + nv; rows = []
    for c in pos:
        for b in B:
            r = [0] * width; r[c:c + nv] = b; rows.append(r)
    return rank_gf(rows, *gf)
def u(j, q):
    pr = Fr(1)
    for i in range(1, j + 1): pr *= 1 - Fr(1, q**i)
    return 1 - pr
def main(qmax):
    total = fails = 0
    for p, k, mp in FIELDS:
        q, ADD, NEG, MUL, INV = make_gf(p, k, mp); gf = (ADD, NEG, MUL, INV)
        if q > qmax: continue
        t0 = time.time(); n_cmp = n_bad = 0
        # --- three parts (Theorem 8)
        planes3 = list(rref_spaces(q, 2, 3)); I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
        for gaps in itertools.product((1, 2, 3), repeat=2):
            pos = F.positions(gaps)
            S2 = sum(q**(6 - dimAV(B, pos, 3, gf)) for B in planes3)
            sig = dimAV(I3, pos, 3, gf)
            nonsing = 1 - Fr(gb(3, 1, q), q**3) + Fr(S2, q**5) - Fr(q**3, q**sig)
            key = tuple(sorted(gaps))
            want = {(1, 1): Fr(1, q), (1, 2): u(2, q), (2, 2): u(2, q), (1, 3): u(2, q), (2, 3): u(3, q) - Fr((q - 1)**2, q**6), (3, 3): u(3, q)}[key]
            for ok in (1 - nonsing == want, lev(F.formulas(gaps)[4], q) == nonsing, sig == 3 + sum(min(g, 3) for g in gaps)):
                n_cmp += 1; n_bad += (not ok)
        # --- four parts (Theorem 9)
        planes4 = list(rref_spaces(q, 2, 4)); hyp4 = list(rref_spaces(q, 3, 4))
        I4 = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
        G4 = 1 - u(4, q)
        for gaps in itertools.product((1, 2, 3, 4), repeat=3):
            pos = F.positions(gaps); S2 = S23 = 0; T3 = Fr(0)
            for B in planes4:
                w = q**(8 - dimAV(B, pos, 4, gf)); S2 += w
                if B[0][3] == 0 and B[1][3] == 0: S23 += w
            for B in hyp4: T3 += Fr(1, q**dimAV(B, pos, 4, gf))
            s4 = dimAV(I4, pos, 4, gf); s3 = dimAV(I4[:3], pos, 4, gf)
            e1 = sum(1 for g in gaps if g == 1); A1 = (q**e1 - 1) // (q - 1)
            A2 = Fr(S23 - gb(3, 2, q) - A1 * (q * q - 1), q - 1)
            A3 = Fr(S2 - gb(4, 2, q) - A1 * (q**3 - 1) - A2 * (q * q - 1), q - 1)
            P4 = 1 - Fr(gb(4, 1, q), q**4) + Fr(S2, q**7) - q**3 * T3 + Fr(q**6, q**s4)
            P3 = 1 - Fr(gb(3, 1, q), q**4) + Fr(S23, q**7) - Fr(q**3, q**s3)
            A1f, A2f, A3f, P4lb, P3f = F.formulas(gaps); H = F.hyper_sum(gaps)
            for ok in (lev(H, q) / q**s4 == T3, lev(A2f, q) == A2, lev(A1f, q) == A1, lev(A3f, q) <= A3, lev(P4lb, q) <= P4,
                       P4 >= G4, lev(P3f, q) == P3, s4 == 4 + sum(min(g, 4) for g in gaps), P4 >= (1 - Fr(1, q)) * P3):
                n_cmp += 1; n_bad += (not ok)
        print("q = %2d: %4d comparisons, %d failed  (%.0f s)" % (q, n_cmp, n_bad, time.time() - t0), flush=True)
        total += n_cmp; fails += n_bad
    print("total: %d comparisons, %d failed" % (total, fails))
    return fails
if __name__ == "__main__":
    sys.exit(1 if main(int(sys.argv[1]) if len(sys.argv) > 1 else 13) else 0)
