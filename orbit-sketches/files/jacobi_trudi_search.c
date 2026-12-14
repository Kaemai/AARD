/*
 * jacobi_trudi_search.c
 *
 * Exhaustive computation of the probability that a Jacobi-Trudi determinant vanishes over a prime field F_p.
 *
 * For a partition lambda with k parts the matrix is  J = ( h_{lambda_i - i + j} ), 1 <= i, j <= k, with h_0 = 1,
 * h_m = 0 for m < 0, and h_1, ..., h_M (M = lambda_1 + k - 1) running over ALL of F_p^M.  The program counts the
 * tuples for which J is singular and compares the exact fraction P with three quantities:
 *
 *   conjectured bound    1 - prod_{i=1}^{j} (1 - p^-i),  j = min(k, lambda_1)
 *                        (Conjecture 5.10 of Anzis, Chen, Gao, Kim, Li and Patrias has j = k; lambda and its
 *                         conjugate have the same P, so the conjecture implies the bound with j = min(k, lambda_1));
 *   bound of this paper  p^-1 + p^-2 + ... + p^-D,  D = side of the Durfee square (Proposition 27);
 *   sharper candidate    1 - prod_{i=1}^{D} (1 - p^-i)   (this one is FALSE; the program lists the violations).
 *
 * It also checks, for every shape, that the corank never exceeds D and that the mean of (p^corank - 1)/(p - 1)
 * equals p^-1 + ... + p^-D exactly (Proposition 27), and that P equals the sharper candidate whenever the D^2
 * hook lengths of the cells of the Durfee square are pairwise distinct (Proposition 28).  It counts the shapes that
 * attain the conjectured bound, and how many of them are shapes of Proposition 28 with D = j.
 *
 * Only partitions with k <= lambda_1 are enumerated; the conjugate shape has the same probability.
 *
 * usage:   ./jacobi_trudi_search p Mmax [kmin kmax]
 *          p prime (2, 3, 5, 7), every partition with lambda_1 + k - 1 <= Mmax and kmin <= k <= kmax (k <= lambda_1).
 * build:   cc -O2 -o jacobi_trudi_search jacobi_trudi_search.c
 *
 * All comparisons are exact (integer arithmetic on counts).  No floating point enters a decision.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned long long u64;
typedef __uint128_t u128;

#define MAXK 16
static int p, Mmax, kmin, kmax;
static long n_shapes = 0, n_conj_viol = 0, n_conj_eq = 0, n_conj_eq_28 = 0, n_sharp_viol = 0, n_distinct = 0, n_distinct_ok = 0;
static long n_corank_bad = 0, n_mean_bad = 0, n_first_bad = 0;
static u64 total_tuples = 0;
static int printed_sharp = 0;

static u64 ipow(u64 b, int e) { u64 r = 1; while (e-- > 0) r *= b; return r; }

/* rank of a k x k matrix over F_2 given as bit rows */
static inline int rank2(unsigned *r, int k) {
    int rk = 0;
    for (int c = 0; c < k; c++) {
        int piv = -1;
        for (int i = rk; i < k; i++) if ((r[i] >> c) & 1u) { piv = i; break; }
        if (piv < 0) continue;
        unsigned t = r[piv]; r[piv] = r[rk]; r[rk] = t;
        for (int i = rk + 1; i < k; i++) if ((r[i] >> c) & 1u) r[i] ^= t;
        rk++;
    }
    return rk;
}

static int inv_tab[64];
/* rank of a k x k matrix over F_p (p odd) */
static inline int rankp(int a[MAXK][MAXK], int k) {
    int rk = 0;
    for (int c = 0; c < k; c++) {
        int piv = -1;
        for (int i = rk; i < k; i++) if (a[i][c]) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != rk) for (int j = 0; j < k; j++) { int t = a[piv][j]; a[piv][j] = a[rk][j]; a[rk][j] = t; }
        int iv = inv_tab[a[rk][c]];
        for (int i = rk + 1; i < k; i++) if (a[i][c]) {
            int f = a[i][c] * iv % p;
            for (int j = c; j < k; j++) a[i][j] = (a[i][j] + (p - f) * a[rk][j]) % p;
        }
        rk++;
    }
    return rk;
}

/* is  cnt / tot  >  1 - prod_{i=1}^{j} (1 - p^-i) ?   exact:  cnt * p^T  >  tot * (p^T - prod (p^i - 1)),  T = j(j+1)/2 */
static int cmp_prod(u64 cnt, u64 tot, int j) {      /* returns -1, 0, 1 for <, =, > */
    u128 pT = 1, pr = 1;
    for (int i = 1; i <= j; i++) { pT *= ipow(p, i); pr *= (ipow(p, i) - 1); }
    u128 lhs = (u128)cnt * pT, rhs = (u128)tot * (pT - pr);
    return lhs < rhs ? -1 : (lhs > rhs ? 1 : 0);
}

static void eval(const int *lam, int k) {
    int M = lam[0] + k - 1;
    int D = 0; for (int i = 0; i < k; i++) if (lam[i] >= i + 1) D++;
    int conj[64]; for (int j = 0; j < lam[0]; j++) { int c = 0; for (int i = 0; i < k; i++) if (lam[i] > j) c++; conj[j] = c; }
    int distinct = 1; { int seen[256]; memset(seen, 0, sizeof seen);
        for (int i = 0; i < D; i++) for (int j = 0; j < D; j++) { int hk = lam[i] - (j + 1) + conj[j] - (i + 1) + 1; if (seen[hk]) distinct = 0; seen[hk] = 1; } }
    u64 tot = ipow(p, M), hist[MAXK + 1]; memset(hist, 0, sizeof hist);
    if (p == 2) {
        int K = k + 1, sh[MAXK]; unsigned mask = (1u << k) - 1;
        for (int i = 0; i < k; i++) sh[i] = lam[i] - (i + 1) + 1 + K;
        for (u64 h = 0; h < tot; h++) {
            u64 W = (1ULL << K) | (h << (K + 1));
            unsigned r[MAXK];
            for (int i = 0; i < k; i++) r[i] = (unsigned)((W >> sh[i]) & mask);
            hist[k - rank2(r, k)]++;
        }
    } else {
        int hv[64]; memset(hv, 0, sizeof hv);
        for (u64 t = 0; t < tot; t++) {
            int a[MAXK][MAXK];
            for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) {
                int idx = lam[i] - (i + 1) + (j + 1);
                a[i][j] = idx < 0 ? 0 : (idx == 0 ? 1 : hv[idx - 1]);
            }
            hist[k - rankp(a, k)]++;
            for (int d = 0; d < M; d++) { if (++hv[d] < p) break; hv[d] = 0; }   /* next tuple */
        }
    }
    n_shapes++; total_tuples += tot;
    u64 cnt = tot - hist[0];
    for (int d = D + 1; d <= k; d++) if (hist[d]) n_corank_bad++;
    /* mean of (p^corank - 1)/(p-1) = sum_{i<=D} p^-i   <=>   sum_d hist[d] (p^d - 1) * p^D = tot * (p^D - 1) */
    { u128 lhs = 0; for (int d = 1; d <= k; d++) lhs += (u128)hist[d] * (ipow(p, d) - 1);
      if (lhs * ipow(p, D) != (u128)tot * (ipow(p, D) - 1)) n_mean_bad++; }
    /* first-moment bound  cnt/tot <= (p^D - 1)/((p-1) p^D) */
    if ((u128)cnt * (p - 1) * ipow(p, D) > (u128)tot * (ipow(p, D) - 1)) n_first_bad++;
    int j = k < lam[0] ? k : lam[0];
    int c1 = cmp_prod(cnt, tot, j);
    if (c1 > 0) { n_conj_viol++; printf("CONJECTURED BOUND VIOLATED: lambda = ("); for (int i = 0; i < k; i++) printf("%d%s", lam[i], i + 1 < k ? "," : ""); printf(")  singular %llu of %d^%d\n", cnt, p, M); }
    if (c1 == 0) { n_conj_eq++; if (distinct && D == j) n_conj_eq_28++; }
    int c2 = cmp_prod(cnt, tot, D);
    if (distinct) { n_distinct++; if (c2 == 0) n_distinct_ok++; }
    if (c2 > 0) { n_sharp_viol++;
        if (printed_sharp < 12) { printed_sharp++;
            printf("  sharper candidate fails: lambda = ("); for (int i = 0; i < k; i++) printf("%d%s", lam[i], i + 1 < k ? "," : "");
            printf("), D = %d: singular %llu of %d^%d\n", D, cnt, p, M); } }
}

static void rec(int *lam, int pos, int k, int last) {
    if (pos == k) { eval(lam, k); return; }
    for (int x = last; x >= 1; x--) { lam[pos] = x; rec(lam, pos + 1, k, x); }
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s p Mmax [kmin kmax]\n", argv[0]); return 2; }
    p = atoi(argv[1]); Mmax = atoi(argv[2]);
    kmin = argc > 3 ? atoi(argv[3]) : 1; kmax = argc > 4 ? atoi(argv[4]) : MAXK - 1;
    if (!(p == 2 || p == 3 || p == 5 || p == 7) || Mmax < 1 || Mmax > 40 || kmax >= MAXK) { fprintf(stderr, "bad arguments\n"); return 2; }
    if (p == 2 && Mmax > 30) { fprintf(stderr, "Mmax too large\n"); return 2; }
    for (int a = 1; a < p; a++) for (int b = 1; b < p; b++) if (a * b % p == 1) inv_tab[a] = b;
    int lam[64];
    for (int k = kmin; k <= kmax; k++)
        for (int l1 = k; l1 + k - 1 <= Mmax; l1++) { lam[0] = l1; rec(lam, 1, k, l1); }
    printf("field F_%d, partitions with lambda_1 + k - 1 <= %d, %d <= k <= %d, k <= lambda_1\n", p, Mmax, kmin, kmax);
    printf("  shapes: %ld   tuples enumerated: %llu\n", n_shapes, total_tuples);
    printf("  corank > Durfee size: %ld shapes   (Proposition 27(i) says 0)\n", n_corank_bad);
    printf("  mean identity fails: %ld shapes   (Proposition 27(ii) says 0)\n", n_mean_bad);
    printf("  P > p^-1 + ... + p^-D: %ld shapes   (Proposition 27(iii) says 0)\n", n_first_bad);
    printf("  distinct Durfee hook lengths: %ld shapes, of which P = 1 - prod_{i<=D}(1 - p^-i): %ld   (Proposition 28 says all)\n", n_distinct, n_distinct_ok);
    printf("  conjectured bound, j = min(k, lambda_1): violated by %ld shapes, attained by %ld\n", n_conj_viol, n_conj_eq);
    printf("     of those that attain it, %ld have distinct Durfee hook lengths and D = j (the shapes of Proposition 28)\n", n_conj_eq_28);
    printf("  sharper candidate with j = D: violated by %ld shapes\n", n_sharp_viol);
    int ok = n_corank_bad == 0 && n_mean_bad == 0 && n_first_bad == 0 && n_distinct == n_distinct_ok;
    printf("RESULT: %s\n", ok ? "Propositions 27 and 28 confirmed on every shape" : "A CHECK FAILED");
    return ok ? 0 : 1;
}
