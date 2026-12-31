"""Independent finite checks for Subcubic minimum-rank words from low-rank commutators.
Use Python 3.10 or later without -O. No third-party packages, Lean files or stored
answers are used as input. These tests do not establish the asymptotic bound.
"""
from collections import Counter, deque
from itertools import product


def apply(u, v):
    return tuple(v[i] for i in u)


def row_rank(u, v):
    # Fraction-free Gaussian elimination on the difference of the transition matrices.
    n = len(u)
    basis = {}
    for i, j in zip(u, v):
        row = [0] * n
        row[i] += 1
        row[j] -= 1
        for col in range(n):
            if row[col] == 0:
                continue
            if col not in basis:
                basis[col] = row
                break
            old = basis[col]
            row = [old[col]*x - row[col]*y for x, y in zip(row, old)]
    return len(basis)


def differences(u, v):
    # The kernel consists of functions constant on each connected component.
    c = list(range(len(u)))
    for i, j in zip(u, v):
        if c[i] != c[j]:
            p, q = c[i], c[j]
            c = [p if x == q else x for x in c]
    return len(c) - len(set(c))


def reachable(start, letters):
    seen = {start: 0}
    queue = deque([start])
    while queue:
        s = queue.popleft()
        for a in letters:
            t = frozenset(a[x] for x in s)
            if t not in seen:
                seen[t] = seen[s]+1
                queue.append(t)
    return seen


def minimum(start, letters):
    return min((len(s), d) for s, d in reachable(start, letters).items())


def sinks(q, letters):
    # Compute transitive closures first, then find the sink components as sets.
    reach = []
    for x in range(len(q)):
        s = frozenset({x})
        while True:
            t = s.union(*(frozenset(a[i] for i in s) for a in letters))
            if t == s:
                break
            s = t
        reach.append(s)
    return {s for s in reach if all(reach[x] == s for x in s)}


def chain_level(q, a, b, direct):
    # Alphabet size two. Words ca and bc may use the original c as their
    # common endpoint letter. Include every word of length zero, one or two.
    words = list(dict.fromkeys([tuple(range(len(q))), a, b, apply(a, a),
                                apply(a, b), apply(b, a), apply(b, b)]))
    if not direct or (apply(a,b) == apply(a,a) and apply(b,a) == apply(b,b)):
        return 0
    graph = []
    for i, u in enumerate(words):
        for j in range(i):
            w = differences(u, words[j])
            if w < direct:
                graph.append((w, u, words[j]))
    part = {u: i for i, u in enumerate(words)}
    for w, u, v in sorted(graph):
        x, y = part[u], part[v]
        if x == y:
            continue
        part = {t: x if i == y else i for t, i in part.items()}
        ab, ba, aa, bb = [part[apply(c, d)] for c, d in ((a,b), (b,a), (a,a), (b,b))]
        if ab == ba or (ab == aa and ba == bb):
            return w
    return direct


def chain_bfs(q, a, b, cap):
    # Independent test with all seven word labels retained, even duplicates.
    images = (tuple(range(len(q))), a, b, apply(a,a), apply(a,b), apply(b,a), apply(b,b))
    adj = [set() for _ in images]
    for j, u in enumerate(images):
        for i in range(j):
            if row_rank(u, images[i]) <= cap:
                adj[i].add(j)
                adj[j].add(i)
    def reach(j, targets):
        seen = {j}
        todo = [j]
        while todo:
            i = todo.pop()
            if i in targets:
                return True
            for x in adj[i] - seen:
                seen.add(x)
                todo.append(x)
        return False
    return reach(4, {3, 5}) and reach(5, {4, 6})


def separators(q, letters, starts):
    # A terminal column is a subset F. Check exactly those F missed by
    # some reachable full image. Find a right context by inverse-image BFS.
    hits = 0
    imgs = [(frozenset(apply(c, a)), frozenset(c)) for c in letters for a in letters]
    for s in range(1, 2**len(q)):
        f = frozenset(i for i in q if s >> i & 1)
        if all(f & t for t in starts):
            continue
        queue = deque([f])
        seen = {f}
        while queue:
            t = queue.popleft()
            if any(t & ca and not t & c for ca, c in imgs):
                hits += 1
                break
            for a in letters:
                u = frozenset(x for x in q if a[x] in t)
                if u not in seen:
                    seen.add(u)
                    queue.append(u)
        else:
            raise AssertionError((letters, f))
    return hits


def binary(n):
    q = frozenset(range(n))
    alphabet = list(product(range(n), repeat=n))
    direct_hist, trade_hist, lengths = Counter(), Counter(), {}
    total, connected, sep, improved = 0, 0, 0, 0
    for a, b in product(alphabet, repeat=2):
        letters = (a, b)
        ab, ba = apply(a, b), apply(b, a)
        gap = row_rank(ab, ba)
        assert gap == differences(ab, ba)
        level = chain_level(q, a, b, gap)
        assert 0 <= level <= gap
        assert chain_bfs(q, a, b, level)
        assert level == 0 or not chain_bfs(q, a, b, level-1)
        starts = reachable(q, letters)
        r, fee = min((len(s), d) for s, d in starts.items())
        if level == 0:
            assert fee <= n-r
        parts = sinks(q, letters)
        if q in parts:
            connected += 1
            sep += separators(q, letters, starts)
            if level == 0:
                assert r == n
        else:
            bills = [minimum(s, letters) for s in parts]
            assert sum(x for x, _ in bills) == r
            assert fee <= sum(d for _, d in bills) + (n - sum(map(len, parts))) * (n-1)
        assert fee <= (n-r)*n*(n-1)//2
        total += 1
        improved += level < gap
        direct_hist[gap] += 1
        trade_hist[level] += 1
        lengths[gap] = max(fee, lengths.get(gap, 0))
    assert total == n**(2*n)
    print('n', n, 'ordered alphabets', total, 'strongly connected', connected,
          'separating columns checked', sep)
    print('  commutator ranks', sorted(direct_hist.items()), 'max lengths', sorted(lengths.items()))
    print('  chain ranks at H=2', sorted(trade_hist.items()), 'strict improvements', improved)
    return total


def cycle_count(u):
    done = set()
    total = 0
    for x in range(len(u)):
        if x in done:
            continue
        trace = set()
        while x not in trace and x not in done:
            trace.add(x)
            x = u[x]
        total += x in trace
        done.update(trace)
    return total


def grid(m):
    # Label (x,y) by x+m*y. Letter 0 is the edited horizontal move.
    q = frozenset(range(m*m))
    a = tuple((2 % m if i == 0 else (i % m + 1) % m) + (i//m)*m for i in range(m*m))
    b = tuple((i+m) % (m*m) for i in range(m*m))
    assert sinks(q, (a, b)) == {q}
    assert len(set(a)) == len(q)-1 and all(i % m == b[i] % m for i in q)
    assert row_rank(apply(a,b), apply(b,a)) == 2
    assert all(i//m == a[i]//m and (i//m+1) % m == b[i]//m for i in q)
    # Use actual words to merge each row. The orbit count of the row map
    # gives a lower bound m for every word.
    def act(s, word):
        for c in word:
            s = {c[i] for i in s}
        return s
    s = set(q)
    while len(s) > m:
        row = next(sorted(i % m for i in s if i//m == y) + [y] for y in range(m)
                   if sum(i//m == y for i in s) > 1)
        i, j, y = row[0], row[1], row[-1]
        u, v = i+m*y, j+m*y
        before = len(s)
        while u != v:
            assert u//m == v//m
            word = [b]*((1-u//m) % m) + [a]*((-u) % m) + [b]*(m-1) + [a]
            dist = (v-u) % m
            s = act(s, word)
            u, = act({u}, word)
            v, = act({v}, word)
            assert (v-u) % m == dist-1
        assert len(s) < before
    assert len(s) == m
    words = [tuple(range(m*m))]
    checked = 0
    for length in range(9):
        for w in words:
            power = tuple(range(m*m))
            for _ in range(m):
                power = apply(power, w)
            assert sum(i == v for i, v in enumerate(power)) >= m*(m-length)
            assert cycle_count(w) >= m-length
            checked += 1
        words = [apply(w, c) for c in (a, b) for w in words]
    return checked


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable assertions')
    print('Total ordered binary automata', sum(binary(n) for n in range(2, 5)))
    print('Grid words checked for sides 2 through 12', sum(grid(m) for m in range(2, 13)))
    print('All finite checks passed.')
