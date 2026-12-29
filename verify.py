"""Independent checks of the exact sum-color cost on complete bipartite graphs.
Run with Python 3.10 or later. No third-party packages are needed.
"""

import csv
from math import isqrt, log, sqrt
from pathlib import Path


def excess_table(limit):
    """Find the best b for each a at the crossing of two monotone functions.

    When a grows, F(r-a,s) falls weakly and a+F(r,s-b) rises.
    Thus the last b at which the first branch is smaller can only grow.
    This gives O(limit**3) operations for the table.
    """
    f = [[0] * (limit + 1) for _ in range(limit + 1)]
    for r in range(1, limit + 1):
        for s in range(1, r + 1):
            b, best = 0, 0
            for a in range(1, r + 1):
                x = f[r - a][s]
                while b < s and x + b + 1 <= a + f[r][s - b - 1]:
                    b += 1
                if b:
                    best = max(best, x + b)
                if b == s:
                    break
                best = max(best, a + f[r][s - b - 1])
            f[r][s] = f[s][r] = best
    return f


def direct(f, r, s):
    return max(min(b + f[r - a][s], a + f[r][s - b])
               for a in range(1, r + 1) for b in range(1, s + 1))


def inverse_triangle(n):
    return (isqrt(8*n + 1) - 1) // 2


def main():
    limit = 300
    f = excess_table(limit)
    for r in range(1, limit + 1):
        for s in range(1, limit + 1):
            value = f[r][s]
            assert max(f[r-1][s], f[r][s-1]) <= value
            assert inverse_triangle(r) * inverse_triangle(s) <= value
            assert value**2 <= 4*r*s
            if max(r, s) <= 36:
                assert value == direct(f, r, s)
    print('Checked the monotone crossing on 90,000 pairs, with direct max-min on 1,296.')

    with Path(__file__).with_name('diagonal.csv').open(encoding='ascii', newline='') as src:
        data = list(csv.DictReader(src))
    assert len(data) == 12000
    first = None
    print('    n    score    gap   historical fit    cube-root scale')
    for n, item in enumerate(data, 1):
        score, gap = int(item['score']), int(item['gap'])
        assert int(item['n']) == n and score + gap == 4*n
        assert 1 <= gap <= 2*n - inverse_triangle(n)**2
        if n <= limit:
            assert score == 2*n + f[n][n]
        fit = sqrt(n) + log(n, 3)
        scale = (n*log(n)**2)**(1/3)
        if first is None and abs(fit - gap) > 2:
            first = n
        if n in {100, 500, 1000, 1500, 1700, 2000, 3000, 5200, 6000, 8000, 10000, 12000}:
            print(f'{n:5d} {score:8d} {gap:6d} {fit:16.3f} {scale:18.3f}')
    assert first == 1700
    print('First difference above two points from the numerical fit at n =', first)


if __name__ == '__main__':
    main()
