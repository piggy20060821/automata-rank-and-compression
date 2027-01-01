"""Check the boundary examples and enumerate binary tables through order 6.

Python 3.10+, standard library. Run without -O. Direct enumeration of all
ordered letters through n=4. The n=5,6 checks use just the opening reduction
of the paper: one permutation up to conjugacy, one arbitrary rank n-1 map.
No test of orbit geometry or of the relative map is used in the enumeration.
"""
from collections import deque
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Enable Python assertions.")


def search(n, letters):
    """Distances from every pair to the diagonal by reverse breadth-first search."""
    pairs = list(combinations(range(n), 2))
    pred = {x: [] for x in pairs}
    pred[()] = []
    for i, j in pairs:
        for a in letters:
            x, y = a[i], a[j]
            dest = () if x == y else (x, y) if x < y else (y, x)
            pred[dest].append((i, j))
    queue = deque([()])
    dist = {(): 0}
    while queue:
        x = queue.popleft()
        for source in pred[x]:
            if source not in dist:
                dist[source] = dist[x] + 1
                queue.append(source)
    del dist[()]
    return dist


def distance(letters, subset):
    """An independent forward breadth-first search on sets of states."""
    start = frozenset(subset)
    queue = deque([start])
    d = {start: 0}
    while queue:
        s = queue.popleft()
        if len(s) == 1:
            return d[s]
        for a in letters:
            t = frozenset(a[i] for i in s)
            if t not in d:
                d[t] = d[s] + 1
                queue.append(t)
    return None


def conjugate(a, name):
    f = [None] * len(a)
    for i, x in enumerate(a):
        f[name[i]] = name[x]
    return tuple(f)


def canonical(a, b):
    # List the permutation first, irrespective of input names.
    if len(set(b)) == len(b):
        a, b = b, a
    n = len(a)
    assert len(set(a)) == n and len(set(b)) == n - 1
    return min((conjugate(a, p), conjugate(b, p)) for p in permutations(range(n)))


def encode(a):
    return ''.join(map(str, a))


def boundary():
    print('Pairs 01 02 03 12 13 23. Triples 012 013 023 123. Then Q.')
    for a, b, row, pair, merger, reset in [
        ('1320', '0232', [2, 4, 3, 6, 1, 5, 7, 5, 8, 6, 9], (1, 2),
         'aabaab', 'baababaab'),
        ('1230', '0210', [4, 5, 1, 3, 6, 2, 7, 6, 5, 6, 8], (1, 3),
         'abaaab', 'baabaaab'),
    ]:
        letters = tuple(tuple(map(int, f)) for f in (a, b))
        sets = [s for k in (2, 3, 4) for s in combinations(range(4), k)]
        assert row == [distance(letters, s) for s in sets]
        assert search(4, letters) == dict(zip(sets[:6], row[:6]))
        labels = {frozenset([i]): 0 for i in range(4)}
        labels.update((frozenset(s), v) for s, v in zip(sets, row))
        for s in sets:
            assert labels[frozenset(s)] == 1 + min(
                labels[frozenset(f[i] for i in s)] for f in letters)
        for start, word in ((pair, merger), (range(4), reset)):
            s = frozenset(start)
            assert labels[s] == len(word)
            for c in word:
                s = frozenset(letters['ab'.index(c)][x] for x in s)
            assert len(s) == 1
        print(a, b, *row)


def tables(n):
    q = range(n)
    if n <= 4:
        yield from product(product(q, repeat=n), repeat=2)
        return
    units = {min(conjugate(u, p) for p in permutations(q)) for u in permutations(q)}
    for f in product(q, repeat=n):
        if len(set(f)) == n - 1:
            for u in sorted(units):
                yield u, f


def census(n):
    classes = {}
    hits = 0
    N = n * (n - 1) // 2
    for count, ab in enumerate(tables(n), 1):
        d = search(n, ab)
        if N not in d.values():
            continue
        assert sorted(d.values()) == list(range(1, N + 1))
        hits += 1
        key = canonical(*ab)
        t = distance(ab, range(n))
        assert t is not None and t == classes.setdefault(key, t)
        assert all(distance(ab, s) == v for s, v in d.items())
    assert count == {3: 729, 4: 65536, 5: 8400, 6: 118800}[n]
    assert len(classes) == {3: 6, 4: 3, 5: 1, 6: 1}[n]
    print('n', n, 'tested', count, 'hits', hits, 'classes', len(classes))
    classic = canonical(tuple(range(1,n)) + (0,), tuple(range(n-1)) + (0,))
    assert classes[classic] == (n - 1)**2
    for (u, f), t in sorted(classes.items()):
        print(' ', encode(u), encode(f), 'reset', t,
              'C' if (u, f) == classic else 'exception')


if __name__ == '__main__':
    boundary()
    for order in range(3, 7):
        census(order)
