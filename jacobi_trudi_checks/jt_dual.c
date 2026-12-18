// For every pattern with last entry k, that is, with every index of the Jacobi-Trudi matrix positive (coding as in jt_patterns.c):
// the matrices J(h) fill a linear space of k x k matrices; its dual D for the pairing sum_ij A_ij B_ij is spanned by the
// differences E_p - E_p' over pairs of positions p, p' that carry the same variable.
// Prints, for each such pattern, L, l = dim D and the number N_r of elements of D of rank r = 0, ..., k (all q^l elements are enumerated).
// args: q k
#include <math.h>
#include "ff.h"
int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "args: q k\n"); return 2; }
    field(atoi(argv[1])); int k = atoi(argv[2]); if (k < 1 || k > 7) return 2;
    long npat = 1; for (int i = 0; i < k; i++) npat *= k;
    for (long pc = 0; pc < npat; pc++) {
        int pt[8], e[8]; long y = pc; for (int i = 0; i < k; i++) { pt[i] = y % k + 1; y /= k; }
        if (pt[k - 1] != k) continue;
        e[k - 1] = pt[k - 1]; for (int i = k - 2; i >= 0; i--) e[i] = e[i + 1] + pt[i];
        int L = e[0], first[64], bp[64], bn[64], l = 0;
        for (int m = 0; m <= L; m++) first[m] = -1;
        for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) { int m = e[i] - k + 1 + j;
            if (first[m] < 0) first[m] = i * k + j; else { bp[l] = first[m]; bn[l] = i * k + j; l++; } }
        printf("DUAL "); for (int i = 0; i < k; i++) printf("%d", pt[i]); printf(" %d %d", L, l);
        if (l * log2((double)q) > 27.0) { printf(" SKIPPED\n"); continue; }
        u64 N = 1; for (int i = 0; i < l; i++) N *= q;
        unsigned char c[64], B[8][8]; memset(c, 0, sizeof c); u64 cnt[9]; memset(cnt, 0, sizeof cnt);
        for (u64 x = 0; x < N; x++) {
            if (x) { int i = 0; while (1) { if (++c[i] < q) break; c[i] = 0; i++; } }
            memset(B, 0, sizeof B);
            for (int b = 0; b < l; b++) if (c[b]) { int p1 = bp[b], p2 = bn[b];
                B[p1 / k][p1 % k] = ADD[B[p1 / k][p1 % k]][c[b]]; B[p2 / k][p2 % k] = ADD[B[p2 / k][p2 % k]][NEG[c[b]]]; }
            cnt[rank8(B, k, k)]++;
        }
        for (int r = 0; r <= k; r++) printf(" %llu", cnt[r]); printf("\n");
    }
    return 0;
}
