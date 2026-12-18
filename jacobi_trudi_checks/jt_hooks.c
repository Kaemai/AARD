// Partitions with Durfee square of side 2 and equal differences: lambda = (a+d, a | b+d, b) in Frobenius notation.
// With psi = 1/H and T(x,y) = sum_{m=0}^{y} psi_m h_{x+y+1-m} = (-1)^y s_{(x|y)}(h), the program enumerates h_1..h_M,
// M = a+b+d+1, and counts the points where T(a,b) = T(a+d,b) = T(a,b+d) = 0.
// Usage: jt_hooks q a b d      Output: "<q^M> <count>"
#include "ff.h"
static int T(const unsigned char *h, const unsigned char *psi, int x, int y) {
    int s = 0; for (int m = 0; m <= y; m++) s = ADD[s][MUL[psi[m]][h[x + y + 1 - m]]]; return s; }
int main(int argc, char **argv) {
    if (argc != 5) { fprintf(stderr, "usage: jt_hooks q a b d\n"); return 2; }
    field(atoi(argv[1])); int a = atoi(argv[2]), b = atoi(argv[3]), d = atoi(argv[4]), M = a + b + d + 1;
    if (a < 0 || b < 0 || d < 1 || M > 40) { fprintf(stderr, "bad arguments\n"); return 2; }
    unsigned char h[64], psi[64]; memset(h, 0, sizeof h); h[0] = 1; psi[0] = 1;
    u64 N = 1, cnt = 0; for (int i = 0; i < M; i++) N *= q;
    for (u64 c = 0; c < N; c++) {
        if (c) { int i = 1; while (1) { if (++h[i] < q) break; h[i] = 0; i++; } }
        for (int m = 1; m <= M; m++) { int s = 0; for (int i = 1; i <= m; i++) s = ADD[s][MUL[h[i]][psi[m - i]]]; psi[m] = NEG[s]; }
        if (T(h, psi, a, b) == 0 && T(h, psi, a + d, b) == 0 && T(h, psi, a, b + d) == 0) cnt++;
    }
    printf("%llu %llu\n", N, cnt); return 0; }
