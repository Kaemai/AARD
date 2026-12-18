
// Exact count of nonsingular block-Hankel matrices: k rows, blocks of widths w_r, entry (i, (r,j)) = u_(r, i+j); the first t_r coefficients of
// block r are prescribed (values given), the others run over F_q.   args: q k b w_1..w_b t_1..t_b then the prescribed values in order
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
static int q, p, deg; static unsigned char ADD[16][16], MUL[16][16], INV[16], NEG[16];
static void field(int qq) { q = qq; int mod = 0;
    if (q == 4) { p = 2; deg = 2; mod = 7; } else if (q == 8) { p = 2; deg = 3; mod = 11; } else if (q == 9) { p = 3; deg = 2; } else { p = q; deg = 1; }
    for (int a = 0; a < q; a++) for (int b = 0; b < q; b++) {
        if (deg == 1) { ADD[a][b] = (a + b) % p; MUL[a][b] = (a * b) % p; }
        else if (p == 2) { ADD[a][b] = a ^ b; int r = 0; for (int i = 0; i < deg; i++) if ((b >> i) & 1) r ^= a << i;
            for (int i = 2 * deg - 2; i >= deg; i--) if ((r >> i) & 1) r ^= mod << (i - deg); MUL[a][b] = r; }
        else { int a0 = a % 3, a1 = a / 3, b0 = b % 3, b1 = b / 3; ADD[a][b] = (a0 + b0) % 3 + 3 * ((a1 + b1) % 3); int c0 = (a0 * b0 + 2 * a1 * b1) % 3, c1 = (a0 * b1 + a1 * b0) % 3; MUL[a][b] = c0 + 3 * c1; } }
    for (int a = 0; a < q; a++) for (int b = 0; b < q; b++) { if (ADD[a][b] == 0) NEG[a] = b; if (a && MUL[a][b] == 1) INV[a] = b; } }
static int singular(unsigned char M[8][8], int n) {
    for (int c = 0; c < n; c++) { int pr = -1; for (int r = c; r < n; r++) if (M[r][c]) { pr = r; break; }
        if (pr < 0) return 1; if (pr != c) for (int j = c; j < n; j++) { unsigned char t = M[c][j]; M[c][j] = M[pr][j]; M[pr][j] = t; }
        unsigned char iv = INV[M[c][c]];
        for (int r = c + 1; r < n; r++) if (M[r][c]) { unsigned char f = NEG[MUL[M[r][c]][iv]]; for (int j = c; j < n; j++) M[r][j] = ADD[M[r][j]][MUL[f][M[c][j]]]; } }
    return 0; }
int main(int argc, char **argv) {
    field(atoi(argv[1])); int k = atoi(argv[2]), b = atoi(argv[3]); int w[8], t[8]; for (int r = 0; r < b; r++) w[r] = atoi(argv[4 + r]); for (int r = 0; r < b; r++) t[r] = atoi(argv[4 + b + r]);
    int a = 4 + 2 * b; unsigned char val[8][24]; int isfree[8][24], var[8][24], nv = 0;
    for (int r = 0; r < b; r++) for (int m = 0; m < k + w[r] - 1; m++) { if (m < t[r]) { isfree[r][m] = 0; val[r][m] = atoi(argv[a++]); } else { isfree[r][m] = 1; var[r][m] = nv++; } }
    u64 N = 1; for (int i = 0; i < nv; i++) N *= q; unsigned char x[64]; memset(x, 0, sizeof x); u64 ns = 0; unsigned char M[8][8];
    for (u64 c = 0; c < N; c++) { if (c) { int i = 0; while (1) { if (++x[i] < q) break; x[i] = 0; i++; } }
        int col = 0; for (int r = 0; r < b; r++) for (int j = 0; j < w[r]; j++, col++) for (int i = 0; i < k; i++) { int m = i + j; M[i][col] = isfree[r][m] ? x[var[r][m]] : val[r][m]; }
        if (!singular(M, k)) ns++; }
    printf("%llu %llu\n", ns, N); return 0; }
