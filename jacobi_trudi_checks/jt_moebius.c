// For fixed k and q: every pattern p in [1,k]^k, coded as in jt_patterns.c (p_i = min(lambda_i - lambda_(i+1) + 1, k) for i < k,
// p_k = min(lambda_k, k); the representative has e_k = p_k, e_i = e_(i+1) + p_i, and row i of the Jacobi-Trudi matrix J is
// (h_(e_i-k+1), ..., h_(e_i)), with h_0 = 1 and h_m = 0 for m < 0).
// Exact number of the h in F_q^L (L = e_1) with det J(h) = 0, by Moebius inversion over the subspaces of F_q^k:
//     #{h : det J(h) != 0} = sum over the subspaces V of (-1)^(dim V) q^(C(dim V, 2)) #{h : J(h) V = 0},
// where #{h : J(h) V = 0} is q^(L - rank) or 0, found by elimination on the linear system that V imposes on h_1, ..., h_L.
// No determinant is computed, so the method is independent of the enumeration in jt_patterns.c.
// args: q k [dump [code]]   with a third argument, one line "PAT pattern L D singular" for each pattern, as jt_patterns prints;
//                           with a fourth, only the pattern with that code, the sum of (p_i - 1) k^(i-1) over i = 1, ..., k
#include <math.h>
#include "ff.h"
#define KM 7
#define LM 50
static int k; static long nsub; static unsigned char *SB, *SD;
static void subspaces(void) {                   // every subspace of F_q^k, by its reduced row echelon basis
    long cap = 0;
    for (int mask = 0; mask < (1 << k); mask++) { int f = 0; long n = 1;
        for (int c = 0; c < k; c++) if ((mask >> c) & 1) for (int c2 = c + 1; c2 < k; c2++) if (!((mask >> c2) & 1)) f++;
        for (int i = 0; i < f; i++) n *= q; cap += n; }
    SB = malloc((size_t)cap * k * k); SD = malloc((size_t)cap); nsub = 0;
    for (int mask = 0; mask < (1 << k); mask++) {
        int pc[KM], d = 0, fr[KM * KM], fc[KM * KM], f = 0; long n = 1;
        for (int c = 0; c < k; c++) if ((mask >> c) & 1) pc[d++] = c;
        for (int r = 0; r < d; r++) for (int c = pc[r] + 1; c < k; c++) if (!((mask >> c) & 1)) { fr[f] = r; fc[f] = c; f++; }
        for (int i = 0; i < f; i++) n *= q;
        unsigned char v[KM * KM]; memset(v, 0, sizeof v);
        for (long x = 0; x < n; x++) {
            if (x) { int i = 0; while (1) { if (++v[i] < q) break; v[i] = 0; i++; } }
            unsigned char *b = SB + (size_t)nsub * k * k; memset(b, 0, (size_t)k * k);
            for (int r = 0; r < d; r++) b[r * k + pc[r]] = 1;
            for (int i = 0; i < f; i++) b[fr[i] * k + fc[i]] = v[i];
            SD[nsub++] = (unsigned char)d;
        }
    }
}
int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "args: q k [dump [code]]\n"); return 2; }
    field(atoi(argv[1])); k = atoi(argv[2]); int dump = argc > 3; long only = argc > 4 ? atol(argv[4]) : -1;
    if (k < 1 || k > KM) { fprintf(stderr, "k must be between 1 and %d\n", KM); return 2; }
    int KK = k * (k + 1) / 2;
    long npat = 1; for (int i = 0; i < k; i++) npat *= k;
    subspaces();
    // sizes: a term of the sum is at most q^(k^2-k) after division by q^off (below); the comparisons use numbers below q^(2 KK); q^L is printed
    if ((k * k - k) * log2((double)q) + log2((double)nsub) > 124.0 || 2 * KK * log2((double)q) > 126.0 || k * k * log2((double)q) > 126.0) {
        fprintf(stderr, "the counts do not fit in 128 bits\n"); return 2; }
    u128 qpow[LM + KM * KM]; qpow[0] = 1; for (int i = 1; i < LM + KM * KM; i++) qpow[i] = qpow[i - 1] * q;
    u128 *NSR = malloc((size_t)npat * sizeof(u128)); int *LL = malloc((size_t)npat * sizeof(int)), *DD = malloc((size_t)npat * sizeof(int));
    char *ERR = calloc((size_t)npat, 1);
    #pragma omp parallel for schedule(dynamic, 4)
    for (long pc = 0; pc < npat; pc++) {
        if (only >= 0 && pc != only) continue;
        int pt[KM], e[KM]; long y = pc; for (int i = 0; i < k; i++) { pt[i] = y % k + 1; y /= k; }
        e[k - 1] = pt[k - 1]; for (int i = k - 2; i >= 0; i--) e[i] = e[i + 1] + pt[i];
        int L = e[0], D = 0; for (int i = 0; i < k; i++) if (e[i] >= k) D++;
        unsigned char rows[KM * KM][LM + 1], eq[LM + 1]; int piv[LM + 1]; i128 ns = 0;
        int off = L > KK ? L - KK : 0;                 // rank <= min(dk, L) and C(d,2) - dk >= -KK, so every term is a multiple of q^off
        for (long s = 0; s < nsub; s++) {
            int d = SD[s], rk = 0, ok = 1; const unsigned char *b = SB + (size_t)s * k * k;
            for (int m = 0; m <= L; m++) piv[m] = -1;
            for (int a = 0; a < d && ok; a++) for (int i = 0; i < k && ok; i++) {       // the equation (J x)_i = 0 for the basis vector x = b[a]
                int lo = e[i] - k + 1, top = e[i], placed = 0;                           // column m is the coefficient of h_m; column 0 is the constant (h_0 = 1)
                for (int m = 0; m <= top; m++) eq[m] = 0;
                for (int j = 0; j < k; j++) if (lo + j >= 0) eq[lo + j] = b[a * k + j];
                for (int m = top; m >= 1; m--) if (eq[m]) {
                    if (piv[m] >= 0) { unsigned char f = NEG[eq[m]]; const unsigned char *r = rows[piv[m]];
                        for (int t = 0; t <= m; t++) if (r[t]) eq[t] = ADD[eq[t]][MUL[f][r[t]]]; }
                    else { unsigned char iv = INV[eq[m]], *r = rows[rk];
                        for (int t = 0; t <= m; t++) r[t] = MUL[iv][eq[t]];
                        piv[m] = rk++; placed = 1; break; }
                }
                if (!placed && eq[0]) ok = 0;                                            // 0 = nonzero constant: no h at all
            }
            if (ok) { u128 term = qpow[d * (d - 1) / 2 + L - rk - off]; if (d & 1) ns -= (i128)term; else ns += (i128)term; }
        }
        if (ns < 0 || (u128)ns > qpow[L - off]) ERR[pc] = 1;
        NSR[pc] = (u128)ns; LL[pc] = L; DD[pc] = D;                                      // nonsingular h: NSR * q^off of q^L
    }
    long badK = 0, badD = 0, eqK = 0, eqD = 0, err = 0, done = 0; char buf[64];
    for (long pc = 0; pc < npat; pc++) {
        if (only >= 0 && pc != only) continue;
        done++;
        int pt[KM]; long y = pc; for (int i = 0; i < k; i++) { pt[i] = y % k + 1; y /= k; }
        int L = LL[pc], D = DD[pc], off = L > KK ? L - KK : 0;
        u128 tot = qpow[L - off], ns = NSR[pc], lhsD = ns, rhsD = tot, lhsK = ns, rhsK = tot, qi = 1, sing = qpow[L] - ns * qpow[off];
        for (int i = 1; i <= k; i++) { qi *= q; if (i <= D) { lhsD *= qi; rhsD *= (qi - 1); } lhsK *= qi; rhsK *= (qi - 1); }
        if (ERR[pc]) err++; if (lhsK < rhsK) badK++; if (lhsK == rhsK) eqK++; if (lhsD < rhsD) badD++; if (lhsD == rhsD) eqD++;
        if (dump) { printf("PAT "); for (int i = 0; i < k; i++) printf("%d", pt[i]); printf(" %d %d %s\n", L, D, dec128(sing, buf)); }
    }
    printf("q=%d k=%d: %ld patterns, %ld subspaces; violations of the bound with k: %ld, with the Durfee side D: %ld; equality with k in %ld patterns, with D in %ld patterns%s\n",
           q, k, done, nsub, badK, badD, eqK, eqD, err ? "; INTERNAL ERROR: a count out of range" : "");
    return err ? 1 : 0;
}
