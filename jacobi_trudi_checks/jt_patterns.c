
// For fixed k and q: every pattern p in [1,k]^k, p_i = min(lambda_i - lambda_(i+1) + 1, k) for i < k and p_k = min(lambda_k, k).
// The representative has e_k = p_k, e_i = e_(i+1) + p_i, row i of the Jacobi-Trudi matrix is (h_(e_i-k+1), ..., h_(e_i)).
// Exact count of the H in F_q^L (L = e_1) with determinant 0, by enumeration of h_1..h_(L-1) and the expansion in the corner variable h_L.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static int q, p, deg; static unsigned char ADD[16][16], MUL[16][16], INV[16], NEG[16];
static void field(int qq) {
    q = qq; int mod = 0;
    if (q == 4) { p = 2; deg = 2; mod = 7; } else if (q == 8) { p = 2; deg = 3; mod = 11; } else if (q == 9) { p = 3; deg = 2; } else { p = q; deg = 1; }
    for (int a = 0; a < q; a++) for (int b = 0; b < q; b++) {
        if (deg == 1) { ADD[a][b] = (a + b) % p; MUL[a][b] = (a * b) % p; }
        else if (p == 2) { ADD[a][b] = a ^ b; int r = 0; for (int i = 0; i < deg; i++) if ((b >> i) & 1) r ^= a << i;
            for (int i = 2 * deg - 2; i >= deg; i--) if ((r >> i) & 1) r ^= mod << (i - deg); MUL[a][b] = r; }
        else { int a0 = a % 3, a1 = a / 3, b0 = b % 3, b1 = b / 3; ADD[a][b] = (a0 + b0) % 3 + 3 * ((a1 + b1) % 3);
            int c0 = (a0 * b0 + 2 * a1 * b1) % 3, c1 = (a0 * b1 + a1 * b0) % 3; MUL[a][b] = c0 + 3 * c1; }
    }
    for (int a = 0; a < q; a++) for (int b = 0; b < q; b++) { if (ADD[a][b] == 0) NEG[a] = b; if (a && MUL[a][b] == 1) INV[a] = b; }
}
static int singular(unsigned char M[8][8], int n) {          // 1 if the n x n matrix is singular
    for (int c = 0; c < n; c++) { int pr = -1; for (int r = c; r < n; r++) if (M[r][c]) { pr = r; break; }
        if (pr < 0) return 1; if (pr != c) for (int j = c; j < n; j++) { unsigned char t = M[c][j]; M[c][j] = M[pr][j]; M[pr][j] = t; }
        unsigned char iv = INV[M[c][c]];
        for (int r = c + 1; r < n; r++) if (M[r][c]) { unsigned char f = NEG[MUL[M[r][c]][iv]]; for (int j = c; j < n; j++) M[r][j] = ADD[M[r][j]][MUL[f][M[c][j]]]; } }
    return 0;
}
int main(int argc, char **argv) {
    field(atoi(argv[1])); int k = atoi(argv[2]); long npat = 1; for (int i = 0; i < k; i++) npat *= k;
    long nbadK = 0, nbadD = 0, neqD = 0, done = 0; double worst = 1e9; char worstp[64] = "";
    long only_pc = argc > 4 ? atol(argv[4]) : -1;
    for (long pc = 0; pc < npat; pc++) {
        if (only_pc >= 0 && pc != only_pc) continue;
        int pt[8]; long y = pc; for (int i = 0; i < k; i++) { pt[i] = y % k + 1; y /= k; }       // pt[0..k-2] = differences, pt[k-1] = last part
        int e[8]; e[k - 1] = pt[k - 1]; for (int i = k - 2; i >= 0; i--) e[i] = e[i + 1] + pt[i];
        int L = e[0], D = 0; for (int i = 0; i < k; i++) if (e[i] >= k) D++;
        int idx[8][8]; for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) idx[i][j] = e[i] - k + j + 1;
        u64 N1 = 1; for (int i = 0; i < L - 1; i++) N1 *= q;
        unsigned char h[80]; memset(h, 0, sizeof h); u128 sing = 0; unsigned char A[8][8], B[8][8];
        for (u64 x = 0; x < N1; x++) {
            if (x) { int i = 1; while (1) { if (++h[i] < q) break; h[i] = 0; i++; } }
            for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) { int d = idx[i][j]; unsigned char v = d < 0 ? 0 : (d == 0 ? 1 : (d == L ? 0 : h[d])); A[i][j] = v; }
            for (int i = 1; i < k; i++) for (int j = 0; j < k - 1; j++) B[i - 1][j] = A[i][j];
            if (k == 1) { sing += 1; continue; }
            if (!singular(B, k - 1)) sing += 1; else if (singular(A, k)) sing += q;
        }
        u128 tot = (u128)N1 * q, ns = tot - sing;
        // bound with D: ns * q^(D(D+1)/2) >= tot * prod_{i<=D} (q^i - 1); the same with k
        u128 lhsD = ns, rhsD = tot, lhsK = ns, rhsK = tot, qi = 1;
        for (int i = 1; i <= k; i++) { qi *= q; if (i <= D) { lhsD *= qi; rhsD *= (qi - 1); } lhsK *= qi; rhsK *= (qi - 1); }
        if (lhsK < rhsK) nbadK++; if (lhsD < rhsD) nbadD++; if (lhsD == rhsD) neqD++;
        double r = (double)lhsD / (double)rhsD; if (r < worst) { worst = r; int o = 0; for (int i = 0; i < k; i++) o += sprintf(worstp + o, "%d", pt[i]); }
        if (lhsD < rhsD || lhsK < rhsK) { printf("VIOLATION q=%d k=%d pattern", q, k); for (int i = 0; i < k; i++) printf(" %d", pt[i]); printf(" L=%d D=%d singular=%llu of %llu\n", L, D, (u64)sing, (u64)tot); }
        if (argc > 3) { printf("PAT "); for (int i = 0; i < k; i++) printf("%d", pt[i]); printf(" %d %d %llu\n", L, D, (u64)sing); }
        done++;
    }
    printf("q=%d k=%d: %ld patterns; violations of the bound with k: %ld, with the Durfee side D: %ld; equality with D in %ld patterns; least ratio %.9f (pattern %s)\n", q, k, done, nbadK, nbadD, neqD, worst, worstp);
    return 0;
}
