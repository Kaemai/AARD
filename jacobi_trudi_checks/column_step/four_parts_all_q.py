"""Four parts, every q: symbolic check.  Standalone; integer arithmetic only.

For a set C of n row positions with gaps g_1..g_(n-1) (each capped at 4) and x uniform, M_w is the n x w matrix
with rows (x_c, .., x_(c+w-1)), c in C, and P_w = Pr[rank M_w = w].  With U running over the subspaces of the
polynomials of degree < 4 and A = span{t^c : c in C}:   P_4 = sum_U (-1)^dim U q^C(dim U, 2) q^(-dim AU).
  lines:        dim AU = n.
  whole space:  dim AU = sigma_4 = 4 + sum min(g, 4).
  hyperplanes:  U = l^perp, dim AU = sigma_4 - kappa(l); kappa(l) by the eleven classes of l below (exact).
  planes:       sum_W q^(2n - dim AW) = [4;2] + A1 (q^3-1) + A2 (q^2-1) + A3 (q-1), where Aj = number of planes U of A
                with (largest degree) - (degree of gcd) = j.  A1, A2 exact; A3 >= an explicit family (lower bound).
The plane term enters P_4 with the sign +, so P_4 >= P4lb, a Laurent polynomial in q.  The program checks, as
polynomials in y = q - 2 with all coefficients >= 0:   P4lb - G_4 (n = 4)   and   P4lb - (1 - q^(3-n)) P_3 (any n).
"""
import itertools, sys, json, time
from math import comb
def lp(c=0, e=0): return {e: c} if c else {}
def ladd(*ps):
    r = {}
    for p in ps:
        for e, c in p.items(): r[e] = r.get(e, 0) + c
    return {e: c for e, c in r.items() if c}
def lmul(a, b):
    r = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items(): r[e1 + e2] = r.get(e1 + e2, 0) + c1 * c2
    return {e: c for e, c in r.items() if c}
def lneg(a): return {e: -c for e, c in a.items()}
ONE = {0: 1}; QM1 = {1: 1, 0: -1}
def qp(e): return {e: 1}
def geo(k): return {i: 1 for i in range(k)}
def lgb(n, k):
    if k == 0 or k == n: return dict(ONE)
    return ladd(lgb(n - 1, k - 1), lmul(qp(k), lgb(n - 1, k)))
# classes of the points l = (l0,l1,l2,l3) off the twisted cubic: (number of points, rule at a gap 2, rule at a gap 3)
# rules for the pair (lambda, lambda') of a gap:  B both zero, L lambda' = rho lambda with rho != 0, R lambda' = 0, P lambda = 0, N none
HCLASS = [({3: 1, 2: -2, 1: 2, 0: -1}, "B", "L"), ({2: 1, 1: -2, 0: 1}, "B", "P"), ({2: 1, 1: -2, 0: 1}, "B", "R"), ({1: 1, 0: -1}, "B", "N"),
          ({2: 1, 1: -3, 0: 2}, "L", "L"), ({1: 1, 0: -1}, "L", "P"), ({1: 1, 0: -1}, "L", "R"),
          ({1: 1, 0: -1}, "R", "R"), ({0: 1}, "R", "N"), ({1: 1, 0: -1}, "P", "P"), ({0: 1}, "P", "N")]
def comps_free(nv, links, pinned):
    par = list(range(nv))
    def f(x):
        while par[x] != x: x = par[x]
        return x
    for a, b in links: par[f(a)] = f(b)
    bad = {f(x) for x in pinned}
    return len({f(x) for x in range(nv)} - bad)
def hyper_sum(gaps):
    nv = len(gaps) + 1
    tot = lmul({1: 1, 0: 1}, qp(nv - sum(1 for g in gaps if g <= 3)))      # the q + 1 points of the twisted cubic
    for size, r2, r3 in HCLASS:
        links = []; pinned = set()
        for i, g in enumerate(gaps):
            rule = "B" if g == 1 else (r2 if g == 2 else (r3 if g == 3 else "N"))
            if rule == "B": pinned |= {i, i + 1}
            elif rule == "L": links.append((i, i + 1))
            elif rule == "R": pinned.add(i + 1)
            elif rule == "P": pinned.add(i)
        tot = ladd(tot, lmul(size, qp(comps_free(nv, links, pinned))))
    return tot
def positions(gaps):
    pos = [0]
    for g in gaps: pos.append(pos[-1] + g)
    return pos
def iota2(gaps, z0, z2):
    pos = positions(gaps); total = 0; i = 0; nC = len(pos)
    while i < nC:
        j = i
        while j + 1 < nC and pos[j + 1] - pos[j] <= 2: j += 1
        a0, a1 = pos[i], pos[j]; Cs = set(pos[i:j + 1])
        holes = [p for p in range(a0, a1) if p not in Cs]
        cov = set()
        for p in holes: cov |= {p, p - 1, p - 2}
        free = len(set(range(a0, a1 - 1)) - cov)
        links = []; pinned = set(); idx = {p: k for k, p in enumerate(holes)}
        for p in holes:
            if p + 2 in idx:
                if z0 and z2: links.append((idx[p], idx[p + 2]))
                elif z0: pinned.add(idx[p])
                elif z2: pinned.add(idx[p + 2])
            if p == a1 - 1 and z0: pinned.add(idx[p])
            if p == a0 + 1 and z2: pinned.add(idx[p])
        total += free + comps_free(len(holes), links, pinned)
        i = j + 1
    return total
def A2_formula(gaps):
    return ladd(geo(iota2(gaps, 0, 0)), lmul(QM1, geo(iota2(gaps, 0, 1))), lmul(QM1, geo(iota2(gaps, 1, 0))), lmul(lmul(QM1, QM1), geo(iota2(gaps, 1, 1))))
def A3_lower(gaps):
    pos = positions(gaps); S = set(pos)
    tot = geo(sum(1 for c in pos if c + 3 in S))                 # c <1, t^3>
    for c in pos:
        if c + 3 in S:
            k = sum(1 for x in pos if c <= x <= c + 3)
            if k == 3: tot = ladd(tot, {2: 1, 0: -1})            # t^c U', U' in <1,t,t^3> or <1,t^2,t^3>
            if k == 4: tot = ladd(tot, {4: 1, 0: -1})            # t^c U', U' in the polynomials of degree <= 3
        if c + 1 in S and c + 4 in S: tot = ladd(tot, QM1)       # t^c <c0 + c1 t, c0^3 t + c1^3 t^4>
        if c + 3 in S and c + 4 in S: tot = ladd(tot, QM1)       # t^c <c0^3 + c1^3 t^3, c0 t^3 + c1 t^4>
    return tot
def formulas(gaps):
    n = len(gaps) + 1; e1 = sum(1 for g in gaps if g == 1)
    s4 = 4 + sum(min(g, 4) for g in gaps); s3 = 3 + sum(min(g, 3) for g in gaps)
    A1 = geo(e1); A2 = A2_formula(gaps); A3 = A3_lower(gaps); H = hyper_sum(gaps)
    S2 = ladd(lgb(4, 2), lmul(A1, {3: 1, 0: -1}), lmul(A2, {2: 1, 0: -1}), lmul(A3, QM1))
    P4lb = ladd(ONE, lneg(lmul(lgb(4, 1), qp(-n))), lmul(qp(1 - 2 * n), S2), lneg(lmul(qp(3 - s4), H)), qp(6 - s4))
    P3 = ladd(ONE, lneg(lmul(lgb(3, 1), qp(-n))), lmul(qp(1 - 2 * n), ladd(lgb(3, 2), lmul(A1, {2: 1, 0: -1}), lmul(A2, QM1))), lneg(qp(3 - s3)))
    return A1, A2, A3, P4lb, P3
def coeffs_in_q_minus_2(d):
    if not d: return []
    lo = min(d); out = [0] * (max(d) - lo + 1)
    for e, c in d.items():
        e -= lo
        for k in range(e + 1): out[k] += c * comb(e, k) * 2**(e - k)
    return out
def main(nmax, outpath):
    G4 = dict(ONE)
    for j in range(1, 5): G4 = lmul(G4, {0: 1, -j: -1})
    with open(outpath, "w") as fh:
        fails = 0; zero = 0
        for gaps in itertools.product(range(1, 5), repeat=3):
            A1, A2, A3, P4lb, P3 = formulas(gaps)
            dA = ladd(P4lb, lneg(G4)); dB = ladd(P4lb, lneg(lmul({0: 1, -1: -1}, P3)))
            cA = coeffs_in_q_minus_2(dA); cB = coeffs_in_q_minus_2(dB)
            okA = all(c >= 0 for c in cA); okB = all(c >= 0 for c in cB)
            fails += (not okA) + (not okB); zero += (not dA)
            fh.write(json.dumps({"gaps": gaps, "A1": A1, "A2": A2, "A3_lower": A3, "P4_lower": P4lb, "P3": P3,
                                 "P4_lower_minus_G4_in_q_minus_2": cA, "P4_lower_minus_(1-1/q)P3_in_q_minus_2": cB, "ok": okA and okB}) + "\n")
        print("n = 4: 64 gap words; P4lb - G4 identically zero for %d; checks with a negative coefficient: %d" % (zero, fails))
        for n in range(5, nmax + 1):
            t0 = time.time(); fails = 0; zero = 0; cnt = 0
            for gaps in itertools.product(range(1, 5), repeat=n - 1):
                A1, A2, A3, P4lb, P3 = formulas(gaps); cnt += 1
                d = ladd(P4lb, lneg(lmul({0: 1, 3 - n: -1}, P3)))
                if not d: zero += 1; continue
                if not all(c >= 0 for c in coeffs_in_q_minus_2(d)): fails += 1; fh.write(json.dumps({"n": n, "gaps": gaps, "fails": True}) + "\n")
            line = "n = %d: %d gap words; three-column step: identically zero %d, negative coefficient %d  (%.0f s)" % (n, cnt, zero, fails, time.time() - t0)
            print(line, flush=True); fh.write(json.dumps({"n": n, "words": cnt, "zero": zero, "fails": fails}) + "\n")
if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 4, sys.argv[2] if len(sys.argv) > 2 else "four_parts_all_q.jsonl")
