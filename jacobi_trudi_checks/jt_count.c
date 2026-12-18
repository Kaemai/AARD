// Exact corank distribution of the Jacobi-Trudi matrix J = (h_(lambda_i - i + j)), i, j = 1..k, over F_q:
// h_0 = 1, h_m = 0 for m < 0, and h_1, ..., h_L (L = lambda_1 + k - 1) run over F_q.  Every h is enumerated.
// args: q lambda_1 ... lambda_k        output: q, lambda, L, q^L and the number of h with corank 0, 1, ..., k
#include <math.h>
#include "ff.h"
int main(int argc, char **argv) {
    if (argc < 3 || argc > 10) { fprintf(stderr, "args: q lambda_1 ... lambda_k (k <= 8)\n"); return 2; }
    field(atoi(argv[1])); int k = argc - 2, lam[8];
    for (int i = 0; i < k; i++) { lam[i] = atoi(argv[2 + i]); if (lam[i] < 1 || (i && lam[i] > lam[i - 1])) { fprintf(stderr, "not a partition\n"); return 2; } }
    int L = lam[0] + k - 1; if (L > 62 || L * log2((double)q) > 36.0) { fprintf(stderr, "too many assignments to enumerate\n"); return 2; }
    int idx[8][8]; for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) idx[i][j] = lam[i] - i + j;      // i, j from 0
    u64 N = 1; for (int i = 0; i < L; i++) N *= q;
    unsigned char h[64], A[8][8]; memset(h, 0, sizeof h); h[0] = 1; u64 cnt[9]; memset(cnt, 0, sizeof cnt);
    for (u64 x = 0; x < N; x++) {
        if (x) { int i = 1; while (1) { if (++h[i] < q) break; h[i] = 0; i++; } }
        for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) { int d = idx[i][j]; A[i][j] = d < 0 ? 0 : h[d]; }
        cnt[k - rank8(A, k, k)]++;
    }
    printf("q=%d lambda=", q); for (int i = 0; i < k; i++) printf(i ? ",%d" : "%d", lam[i]);
    printf(" L=%d total=%llu corank:", L, N); for (int c = 0; c <= k; c++) printf(" %llu", cnt[c]); printf("\n"); return 0;
}
