"""Independent finite checks for Counting state sets with long compression times.
Run with Python 3.10 or later. No Lean or third-party packages are used here.
"""
from itertools import combinations, product
from math import comb
from collections import deque
from fractions import Fraction


def cap(k, s):
    a = 1
    while comb(a + 1, 2) <= s:
        a += 1
    b = s - comb(a, 2)
    return comb(k - 2 + a, k) + comb(k - 2 + b, k - 1)


def members(x):
    while x:
        y = x & -x
        yield y.bit_length() - 1
        x -= y


def lists(n, rows):
    # A last row either contributes a pair missed by all earlier rows,
    # or can be left out. The second option is needed for arbitrary subfamilies.
    pairs = list(combinations(range(n), 2))
    marks = [sum(1 << pairs.index(e) for e in combinations(r, 2)) for r in rows]
    unions, best = [0], [0]
    for mask in range(1, 1 << len(rows)):
        r = next(members(mask))
        unions.append(unions[mask ^ (1 << r)] | marks[r])
        best.append(max(best[q] + bool(marks[i] & ~unions[q])
                        for i in members(mask) for q in (mask ^ (1 << i),)))
    return best


def families(n, k):
    best = lists(n, list(combinations(range(n), k)))
    maximum = [0] * (comb(n-k+2, 2) + 1)
    for mask, s in enumerate(best):
        maximum[s] = max(maximum[s], mask.bit_count())
    assert all(m == cap(k, s) for s, m in enumerate(maximum))
    print('families', n, k, len(best), 'maxima', maximum)


def rank_check():
    rows = [tuple(map(int, x)) for x in '012 023 034 045 015 124 235 134 245 135'.split()]
    pairs = list(combinations(range(1, 6), 2))
    # Oriented boundary projected onto pairs avoiding 0.
    a = [[Fraction(0) for _ in pairs] for _ in rows]
    for i, r in enumerate(rows):
        for j in range(3):
            edge = r[:j] + r[j + 1:]
            if 0 not in edge:
                a[i][pairs.index(edge)] = Fraction((-1)**j)
    det = Fraction(1)
    for c in range(10):
        p = next(j for j in range(c, 10) if a[j][c])
        if p != c:
            a[c], a[p] = a[p], a[c]
            det *= -1
        b = a[c][c]
        det *= b
        a[c] = [x/b for x in a[c]]
        for j in range(c+1, 10):
            a[j] = [x-a[j][c]*y for x, y in zip(a[j], a[c])]
    mu = lists(6, rows)[-1]
    assert abs(det) == 2 and mu == 9
    print('ten triples', 'mu', mu, 'absolute determinant', abs(det))


def automata(n):
    # Generate all ordered binary alphabets, including repeated letters.
    q = (1 << n) - 1
    m = [x.bit_count() for x in range(1 << n)]
    maps = []
    for f in product(range(n), repeat=n):
        maps.append([sum(1 << v for v in {f[i] for i in members(x)}) for x in range(q+1)])
    tests = 0
    peaks = []
    for k in range(2, n+1):
        M = comb(n-k+2, 2)
        lim = [cap(k, s) for s in range(M+1)]
        rows = [x for x in range(q+1) if m[x] == k]
        peak = 0
        for f, g in product(maps, repeat=2):
            # Reverse breadth-first search from the direct losses.
            prev = {x: [] for x in rows}
            h = {}
            for x in rows:
                for y in (f[x], g[x]):
                    if m[y] < k:
                        h[x] = 1
                    else:
                        prev[y].append(x)
            todo = deque(h)
            while todo:
                x = todo.popleft()
                for z in prev[x]:
                    if z not in h:
                        h[z] = 1 + h[x]
                        todo.append(z)
            assert all(sum(t >= M-s+1 for t in h.values()) <= lim[s] for s in range(M+1))
            peak = max(peak, sum(t >= 4 for t in h.values()))
            tests += M+1
        peaks.append(peak)
        if n >= 4:
            assert peak == comb(n-3,k)+3*comb(n-3,k-1)
    print('binary actions', n, len(maps)**2, 'tail tests', tests, 'maxima at four', peaks)


def classical(n):
    # Ordinary forward images of each subset through all words of length ≤ 3.
    rotation = [(x-1) % n for x in range(n)]
    fold = [0 if x == 1 else x for x in range(n)]
    start = set(range(n))
    for f in ([rotation]*(n-1)+[fold])*(n-1):
        start = {f[x] for x in start}
    assert start == {0}
    counts = []
    for k in range(2, n+1):
        count = 0
        for row in combinations(range(n), k):
            current = [set(row)]
            for _ in range(3):
                current = [{f[x] for x in s} for f in (rotation,fold) for s in current]
            count += all(len(s)==k for s in current)
        assert count == comb(n-3,k)+3*comb(n-3,k-1)
        counts.append(count)
    print('circular witness', n, counts)


if __name__ == '__main__':
    for args in [(4, 2), (5, 3), (6, 4)]:
        families(*args)
    rank_check()
    for n in [2, 3, 4]:
        automata(n)
    for n in range(4, 13):
        classical(n)
