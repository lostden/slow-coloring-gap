/* Exact diagonal for the slow-coloring excess on complete bipartite graphs.
   Build with cc -O3 -std=c99 diagonal.c -o diagonal
   Run ./diagonal > diagonal.csv
   F(r,s) <= r+s <= 24000, so unsigned short is sufficient. */
#ifdef HEADERLESS_CRT
/* For the Windows Lean toolchain with no system headers installed. */
int printf(const char *, ...);
#else
#include <stdio.h>
#endif

enum { LIMIT = 12000 };
static unsigned short f[LIMIT + 1][LIMIT + 1];

/* Is the value at least k?  At a given a, the first inequality requires
       b >= max(1, k - F(r-a,s)).
   This minimum is nondecreasing in a.  Choosing it also makes the second
   inequality as easy as possible.  When that inequality fails, EVERY
   subsequent a below k - F(r,s-b) fails.  This allows a jump. */
static int reachable(int r, int s, int k)
{
    int a = 1;
    while (a <= r) {
        int b = k - f[r - a][s];
        if (b < 1) b = 1;
        if (b > s) return 0;
        int need = k - f[r][s - b];
        if (need <= a) return 1;
        a = need;
    }
    return 0;
}

int main(void)
{
    printf("n,score,gap\n");
    for (int r = 1; r <= LIMIT; ++r) {
        for (int s = 1; s <= r; ++s) {
            int z = f[r - 1][s];
            if (z < f[r][s - 1]) z = f[r][s - 1];
            while (reachable(r, s, z + 1)) ++z;
            f[r][s] = f[s][r] = (unsigned short)z;
        }
        printf("%d,%d,%d\n", r, 2*r + f[r][r], 2*r - f[r][r]);
    }
    return 0;
}
