// Self-test of the tables in ff.h: for each supported q the tables define a field with q elements.
#include "ff.h"
int main(void) {
    int qs[9] = {2, 3, 4, 5, 7, 8, 9, 11, 13}, bad = 0;
    for (int t = 0; t < 9; t++) {
        field(qs[t]); int ok = 1;
        for (int a = 0; a < q; a++) { if (ADD[a][0] != a || MUL[a][1] != a || MUL[a][0] != 0 || ADD[a][NEG[a]] != 0 || (a && MUL[a][INV[a]] != 1)) ok = 0;
            for (int b = 0; b < q; b++) { if (ADD[a][b] != ADD[b][a] || MUL[a][b] != MUL[b][a] || ADD[a][b] >= q || MUL[a][b] >= q || (a && b && !MUL[a][b])) ok = 0;
                for (int c = 0; c < q; c++) if (ADD[ADD[a][b]][c] != ADD[a][ADD[b][c]] || MUL[MUL[a][b]][c] != MUL[a][MUL[b][c]] || MUL[a][ADD[b][c]] != ADD[MUL[a][b]][MUL[a][c]]) ok = 0; } }
        int s = 0, n = 0; do { s = ADD[s][1]; n++; } while (s);                 // additive order of 1 = the characteristic
        if (n != fp) ok = 0;
        printf("F_%d: %s (characteristic %d)\n", q, ok ? "field axioms hold" : "FAILED", n); bad += !ok;
    }
    return bad;
}
