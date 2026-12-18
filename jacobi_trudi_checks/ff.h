// Arithmetic of the finite fields F_q for q = 2, 3, 4, 5, 7, 8, 9, 11, 13, by tables.
// F_4 = F_2[x]/(x^2+x+1), F_8 = F_2[x]/(x^3+x+1), F_9 = F_3[i]/(i^2+1); an element is coded by its coefficients, in base p.
#ifndef FF_H
#define FF_H
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; typedef unsigned __int128 u128; typedef __int128 i128;
static int q, fp, fdeg; static unsigned char ADD[16][16], MUL[16][16], INV[16], NEG[16];
static void field(int qq) {
    int mod = 0; q = qq;
    if (q == 4) { fp = 2; fdeg = 2; mod = 7; } else if (q == 8) { fp = 2; fdeg = 3; mod = 11; } else if (q == 9) { fp = 3; fdeg = 2; }
    else if (q == 2 || q == 3 || q == 5 || q == 7 || q == 11 || q == 13) { fp = q; fdeg = 1; }
    else { fprintf(stderr, "field size %d is not supported\n", q); exit(2); }
    for (int a = 0; a < q; a++) for (int b = 0; b < q; b++) {
        if (fdeg == 1) { ADD[a][b] = (a + b) % fp; MUL[a][b] = (a * b) % fp; }
        else if (fp == 2) { int r = 0; ADD[a][b] = a ^ b; for (int i = 0; i < fdeg; i++) if ((b >> i) & 1) r ^= a << i;
            for (int i = 2 * fdeg - 2; i >= fdeg; i--) if ((r >> i) & 1) r ^= mod << (i - fdeg);
            MUL[a][b] = r; }
        else { int a0 = a % 3, a1 = a / 3, b0 = b % 3, b1 = b / 3; ADD[a][b] = (a0 + b0) % 3 + 3 * ((a1 + b1) % 3);
            MUL[a][b] = (a0 * b0 + 2 * a1 * b1) % 3 + 3 * ((a0 * b1 + a1 * b0) % 3); }
    }
    for (int a = 0; a < q; a++) for (int b = 0; b < q; b++) { if (ADD[a][b] == 0) NEG[a] = b; if (a && MUL[a][b] == 1) INV[a] = b; }
}
// rank of an nr x nc matrix over F_q (the matrix is destroyed)
static __attribute__((unused)) int rank8(unsigned char M[8][8], int nr, int nc) {
    int rk = 0;
    for (int c = 0; c < nc && rk < nr; c++) {
        int pr = -1; for (int r = rk; r < nr; r++) if (M[r][c]) { pr = r; break; }
        if (pr < 0) continue;
        if (pr != rk) for (int j = c; j < nc; j++) { unsigned char t = M[rk][j]; M[rk][j] = M[pr][j]; M[pr][j] = t; }
        unsigned char iv = INV[M[rk][c]];
        for (int r = rk + 1; r < nr; r++) if (M[r][c]) { unsigned char f = NEG[MUL[M[r][c]][iv]];
            for (int j = c; j < nc; j++) M[r][j] = ADD[M[r][j]][MUL[f][M[rk][j]]]; }
        rk++;
    }
    return rk;
}
// decimal form of a 128-bit number
static __attribute__((unused)) char *dec128(u128 x, char *buf) {
    char t[48]; int n = 0; if (!x) t[n++] = '0'; while (x) { t[n++] = (char)('0' + (int)(x % 10)); x /= 10; }
    for (int i = 0; i < n; i++) buf[i] = t[n - 1 - i];
    buf[n] = 0; return buf;
}
#endif
