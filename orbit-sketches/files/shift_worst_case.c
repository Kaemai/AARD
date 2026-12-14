/*
 * shift_worst_case.c -- exhaustive worst cases for Krylov matrices over a prime field F_p.
 *
 * Accompanies Orbit_sketch_proof.pdf (version 5, Section 12).  Plain C, no libraries beyond the
 * standard one.  Compile and run:
 *
 *     cc -O2 -o shift_worst_case shift_worst_case.c
 *     ./shift_worst_case one p n k [g_0 ... g_(n-1)]
 *     ./shift_worst_case two p n [unit]
 *     ./shift_worst_case table [level]
 *
 * "one":   Z is the transpose of the companion matrix of the monic polynomial
 *          g = t^n + g_(n-1) t^(n-1) + ... + g_0 (default g = t^n, the shift).  The Krylov matrix
 *          O_k(Z, s) has rows s, sZ, ..., sZ^(k-1); row j holds the coefficients of t^j h mod g,
 *          h the polynomial with coefficient vector s.  For EVERY subspace W of dimension k of
 *          F_p^n (one basis in reduced echelon form each) and EVERY seed s it tests whether
 *          det(O_k(Z, s) B_W) = 0, and it reports the largest number of failing seeds over all
 *          subspaces, and the largest number of failing nonsingular seeds (those with O_n(Z, s)
 *          nonsingular; for g = t^n: s_1 != 0), each with a subspace that attains it.
 *
 * "two":   Z = Z' = the shift.  For EVERY n x n matrix A and EVERY pair of seeds (with "unit":
 *          every pair of seeds with first entry 1) it forms M = T(s) A T(s')^T, T(s) the upper
 *          triangular Toeplitz matrix with first row s, and its leading minors P_1, ..., P_n.
 *          For each i it reports, over the matrices of rank at least i, the largest number of
 *          pairs with P_i = 0 and the largest number of pairs with some P_j = 0, j <= i.
 *
 * "table": runs the "one" cases behind Table 3 of the paper.  Level 1 (default) takes seconds,
 *          level 2 about a minute, level 3 several minutes more (the largest cases).
 *
 * Some values to compare with (Theorem 19 (iii) gives the bounds 2/p - p^(-1-j) and
 * (1 - p^-j)/(p - 1), j = min(k, n-k)):
 *     one 2 5 3  ->  28 of 32 seeds (7/8);     nonsingular: 12 of 16 (3/4)
 *     one 3 5 3  ->  153 of 243 (17/27);       nonsingular: 72 of 162 (4/9)
 *     one 5 5 3  ->  1225 of 3125 (49/125);    nonsingular: 600 of 2500 (6/25)
 *     one 2 9 5  ->  456 of 512 (57/64);       nonsingular: 200 of 256 (25/32)
 *     one 5 3 2 4 0 0  (the circulant t^3 - 1 over F_5)  ->  45 of 125 (9/25)
 *     two 3 3    ->  i = 2: some minor vanishes for at most 633 of 729 pairs (1 - (2/3)^5)
 *     two 5 3 unit -> i = 2: at most 305 of 625 pairs (1 - (4/5)^3)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 12

static int p, n, k;
static int g[MAXN];
static int inv[64];

static void setup_field(void) {
    if (p < 2 || p > 61) { fprintf(stderr, "p must be a prime between 2 and 61\n"); exit(2); }
    for (int a = 1; a < p; a++)
        for (int b = 1; b < p; b++)
            if (a * b % p == 1) inv[a] = b;
}

static long ipow(long b, int e) { long r = 1; while (e-- > 0) r *= b; return r; }

/* rank of an r x c matrix over F_p (the matrix is overwritten) */
static int rank_mod(int M[MAXN][MAXN], int r, int c) {
    int rk = 0;
    for (int col = 0; col < c && rk < r; col++) {
        int pv = -1;
        for (int a = rk; a < r; a++) if (M[a][col]) { pv = a; break; }
        if (pv < 0) continue;
        for (int j = 0; j < c; j++) { int t = M[rk][j]; M[rk][j] = M[pv][j]; M[pv][j] = t; }
        int iv = inv[M[rk][col]];
        for (int a = rk + 1; a < r; a++) if (M[a][col]) {
            int f = M[a][col] * iv % p;
            for (int j = col; j < c; j++) M[a][j] = (M[a][j] + (p - f) * M[rk][j]) % p;
        }
        rk++;
    }
    return rk;
}

/* is the leading d x d block of M singular? (M is copied) */
static int singular(int M[MAXN][MAXN], int d) {
    int C[MAXN][MAXN];
    for (int a = 0; a < d; a++) for (int b = 0; b < d; b++) C[a][b] = M[a][b];
    return rank_mod(C, d, d) < d;
}

/* ------------------------------------------------------------------ one side */
static unsigned char *O;        /* O[seed][row][col], rows t^i h mod g for i < k */
static unsigned char *unit;     /* is the seed nonsingular? */
static long nseeds;
static int W[MAXN][MAXN], Wbest[MAXN][MAXN], Wbest_u[MAXN][MAXN];
static long worst_all, worst_units;
static long long nsub;

static void eval_subspace(void) {
    long bad = 0, bad_u = 0;
    int M[MAXN][MAXN];
    for (long h = 0; h < nseeds; h++) {
        const unsigned char *Oh = O + h * k * n;
        for (int i = 0; i < k; i++)
            for (int j = 0; j < k; j++) {
                int s = 0;
                for (int c = 0; c < n; c++) s += Oh[i * n + c] * W[j][c];
                M[i][j] = s % p;
            }
        if (rank_mod(M, k, k) < k) { bad++; bad_u += unit[h]; }
    }
    nsub++;
    if (bad > worst_all) { worst_all = bad; memcpy(Wbest, W, sizeof W); }
    if (bad_u > worst_units) { worst_units = bad_u; memcpy(Wbest_u, W, sizeof W); }
}

static int piv[MAXN];
static void fill_free(int idx, int nfree, int fr[][2]) {
    if (idx == nfree) { eval_subspace(); return; }
    for (int v = 0; v < p; v++) { W[fr[idx][0]][fr[idx][1]] = v; fill_free(idx + 1, nfree, fr); }
}
static void choose_pivots(int i, int start) {      /* every reduced echelon basis: pivots, then free entries */
    if (i == k) {
        int fr[MAXN * MAXN][2], nf = 0;
        memset(W, 0, sizeof W);
        for (int a = 0; a < k; a++) {
            W[a][piv[a]] = 1;
            for (int c = piv[a] + 1; c < n; c++) {
                int is_pivot = 0;
                for (int b = 0; b < k; b++) if (piv[b] == c) is_pivot = 1;
                if (!is_pivot) { fr[nf][0] = a; fr[nf][1] = c; nf++; }
            }
        }
        fill_free(0, nf, fr);
        return;
    }
    for (int c = start; c <= n - (k - i); c++) { piv[i] = c; choose_pivots(i + 1, c + 1); }
}

static void print_basis(int B[MAXN][MAXN]) {
    for (int a = 0; a < k; a++) {
        printf(" (");
        for (int c = 0; c < n; c++) printf("%d%s", B[a][c], c + 1 < n ? " " : "");
        printf(")");
    }
    printf("\n");
}

static void run_one(int verbose) {
    nseeds = ipow(p, n);
    O = malloc((size_t)nseeds * k * n);
    unit = malloc((size_t)nseeds);
    long nunits = 0;
    for (long h = 0; h < nseeds; h++) {
        int r[MAXN], full[MAXN][MAXN];
        long x = h;
        for (int c = 0; c < n; c++) { r[c] = x % p; x /= p; }
        for (int i = 0; i < n; i++) {                      /* rows t^i h mod g */
            if (i < k) for (int c = 0; c < n; c++) O[(h * k + i) * n + c] = (unsigned char)r[c];
            for (int c = 0; c < n; c++) full[i][c] = r[c];
            int top = r[n - 1], nr[MAXN];
            nr[0] = 0;
            for (int c = 1; c < n; c++) nr[c] = r[c - 1];
            if (top) for (int c = 0; c < n; c++) nr[c] = ((nr[c] - top * g[c]) % p + p) % p;
            memcpy(r, nr, sizeof r);
        }
        unit[h] = (unsigned char)(rank_mod(full, n, n) == n);
        nunits += unit[h];
    }
    worst_all = worst_units = -1;
    nsub = 0;
    choose_pivots(0, 0);
    printf("p=%d n=%d k=%d modulus t^%d", p, n, k, n);
    for (int i = n - 1; i >= 0; i--) if (g[i]) printf(" + %d t^%d", g[i], i);
    printf(": %lld subspaces, %ld seeds, %ld nonsingular\n", nsub, nseeds, nunits);
    printf("   largest number of failing seeds: %ld of %ld = %.6f\n", worst_all, nseeds, (double)worst_all / nseeds);
    printf("   largest number of failing nonsingular seeds: %ld of %ld = %.6f\n", worst_units, nunits,
           nunits ? (double)worst_units / nunits : 0.0);
    if (verbose) {
        printf("   a worst subspace (all seeds), basis:"); print_basis(Wbest);
        printf("   a worst subspace (nonsingular seeds), basis:"); print_basis(Wbest_u);
    }
    free(O); free(unit);
}

/* ------------------------------------------------------------------ two sides */
static void run_two(int unit_only) {
    long ns = ipow(p, n), nA = ipow(p, n * n);
    int (*T)[MAXN][MAXN] = malloc((size_t)ns * sizeof *T);
    int *first = malloc((size_t)ns * sizeof(int));
    for (long h = 0; h < ns; h++) {
        int s[MAXN] = {0};
        long x = h;
        for (int c = 0; c < n; c++) { s[c] = x % p; x /= p; }
        first[h] = s[0];
        for (int i = 0; i < n; i++) for (int c = 0; c < n; c++) T[h][i][c] = (c >= i) ? s[c - i] : 0;
    }
    long npairs = unit_only ? (ns / p) * (ns / p) : ns * ns;
    long maxPi[MAXN + 1] = {0}, maxSome[MAXN + 1] = {0}, argSome[MAXN + 1] = {0};
    for (long a = 0; a < nA; a++) {
        int A[MAXN][MAXN], B[MAXN][MAXN];
        long x = a;
        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { A[i][j] = x % p; x /= p; }
        memcpy(B, A, sizeof B);
        int rk = rank_mod(B, n, n);
        if (rk == 0) continue;
        long cPi[MAXN + 1] = {0}, cSome[MAXN + 1] = {0};
        for (long h = 0; h < ns; h++) {
            if (unit_only && first[h] != 1) continue;
            int LA[MAXN][MAXN];
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) {
                int s = 0;
                for (int c = i; c < n; c++) s += T[h][i][c] * A[c][j];
                LA[i][j] = s % p;
            }
            for (long h2 = 0; h2 < ns; h2++) {
                if (unit_only && first[h2] != 1) continue;
                int M[MAXN][MAXN];
                for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) {      /* R = T(s')^T */
                    int s = 0;
                    for (int c = j; c < n; c++) s += LA[i][c] * T[h2][j][c];
                    M[i][j] = s % p;
                }
                int some = 0;
                for (int i = 1; i <= rk; i++) {
                    if (singular(M, i)) { cPi[i]++; some = 1; }
                    if (some) cSome[i]++;
                }
            }
        }
        for (int i = 1; i <= rk; i++) {
            if (cPi[i] > maxPi[i]) maxPi[i] = cPi[i];
            if (cSome[i] > maxSome[i]) { maxSome[i] = cSome[i]; argSome[i] = a; }
        }
    }
    printf("p=%d n=%d, the shift on both sides, every matrix A, %s: %ld pairs\n", p, n,
           unit_only ? "every pair of seeds with first entry 1" : "every pair of seeds", npairs);
    for (int i = 1; i <= n; i++) {
        printf("   i=%d: P_i = 0 for at most %ld pairs (%.6f); some P_j = 0, j <= i, for at most %ld pairs (%.6f), at A =",
               i, maxPi[i], (double)maxPi[i] / npairs, maxSome[i], (double)maxSome[i] / npairs);
        long a = argSome[i];
        for (int r = 0; r < n; r++) {
            printf(" (");
            for (int c = 0; c < n; c++) { printf("%ld%s", a % p, c + 1 < n ? " " : ""); a /= p; }
            printf(")");
        }
        printf("\n");
    }
    free(T); free(first);
}

/* ------------------------------------------------------------------ the cases of Table 3 */
static double subspaces(int q, int nn, int kk) {      /* the Gaussian binomial coefficient */
    double r = 1;
    for (int i = 0; i < kk; i++) r *= (ipow(q, nn - i) - 1.0) / (ipow(q, i + 1) - 1.0);
    return r;
}

static void run_table(int level) {
    static const int fields[4] = {2, 3, 5, 7};
    static const int nmax[4] = {9, 7, 6, 5};
    double limit = level >= 3 ? 3e9 : level == 2 ? 1e8 : 3e6;
    memset(g, 0, sizeof g);
    for (int f = 0; f < 4; f++)
        for (n = 3; n <= nmax[f]; n++)
            for (k = 1; k < n; k++) {
                p = fields[f];
                setup_field();
                double cost = subspaces(p, n, k) * (double)ipow(p, n);
                if (cost > limit) { printf("p=%d n=%d k=%d: skipped at this level\n", p, n, k); continue; }
                run_one(0);
            }
}

int main(int argc, char **argv) {
    if (argc >= 5 && !strcmp(argv[1], "one")) {
        p = atoi(argv[2]); n = atoi(argv[3]); k = atoi(argv[4]);
        if (n < 1 || n > 10 || k < 1 || k > n) { fprintf(stderr, "need 1 <= k <= n <= 10\n"); return 2; }
        setup_field();
        for (int i = 0; i < n; i++) g[i] = (argc > 5 + i) ? ((atoi(argv[5 + i]) % p) + p) % p : 0;
        run_one(1);
        return 0;
    }
    if (argc >= 4 && !strcmp(argv[1], "two")) {
        p = atoi(argv[2]); n = atoi(argv[3]);
        if (n < 1 || n > 4) { fprintf(stderr, "need 1 <= n <= 4\n"); return 2; }
        setup_field();
        run_two(argc > 4 && !strcmp(argv[4], "unit"));
        return 0;
    }
    if (argc >= 2 && !strcmp(argv[1], "table")) {
        run_table(argc > 2 ? atoi(argv[2]) : 1);
        return 0;
    }
    fprintf(stderr, "usage: %s one p n k [g_0 ... g_(n-1)] | two p n [unit] | table [level]\n", argv[0]);
    return 2;
}
