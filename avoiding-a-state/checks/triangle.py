"""Avoiding a state by counting suffix images, v2. Xinping Su, 2026, CC BY 4.0.

Construct a word under the theorem's promise. Letters act from left to right.
Call avoiding(T, P, Counter()) with a list T of transition tables over range(n)
and a nonempty frozenset P. Words are tuples of zero-based letter indices.
The optional exhaustive audits below use an independent subset search. Run
python3 -B triangle.py without the -O flag to keep all assertions enabled.
"""

from collections import Counter, deque
from functools import reduce
from itertools import product, combinations_with_replacement
from math import gcd
from random import Random


def letter(X, a):
    return frozenset(a[x] for x in X)


def run(X, w, T):
    for i in w:
        X = letter(X, T[i])
    return X


def brute(T):
    n = len(T[0])
    Q = frozenset(range(n))
    table = {Q: ()}
    q = deque([Q])
    while q:
        X = q.popleft()
        for i, a in enumerate(T):
            Y = letter(X, a)
            if Y not in table:
                table[Y] = table[X] + (i,)
                q.append(Y)
    return table


def path(X, Y, T):
    dist = {x: (x, ()) for x in sorted(X)}
    q = deque(sorted(X))
    while q:
        x = q.popleft()
        if x in Y:
            return dist[x]
        for i, a in enumerate(T):
            z = a[x]
            if z not in dist:
                start, w = dist[x]
                dist[z] = (start, w + (i,))
                q.append(z)
    raise AssertionError("reachability contradicted")


def domain(P, T):
    S = P
    while True:
        X = S.union(*(letter(S, a) for a in T))
        if len(X) == len(S):
            return S
        S = X


def tri(m):
    return m * (m + 1) // 2


def limit(N):
    return tri(N) - min(2, N - 1)


def include(V, d):
    """Incremental integral elimination over Q. Return whether d was retained."""
    for j, b in sorted(V.items()):
        a = d[j]
        if a:
            d = tuple(b[j] * x - a * y for x, y in zip(d, b))
            g = reduce(gcd, d, 0)
            if g > 1:
                d = tuple(x // g for x in d)
    for j, x in enumerate(d):
        if x:
            V[j] = d
            return True
    return False


def last(Q, X, T, w, D, P, stats):
    n = len(Q)
    C = n - len(X)
    assert len(D) == len(X)
    x = tuple(int(i in X) for i in range(n))
    V = {}
    pending = deque([((), x)])
    labels = tuple(next(iter(run({i}, w, T))) for i in range(n))
    while pending:
        u, r = pending.popleft()
        assert len(u) <= C + 1 and sum(r) == len(X) and len(V) <= C
        Y = frozenset(i for i, b in enumerate(r) if b)
        assert Y == run(X, u, T)
        if not P <= Y or not D <= letter(Y, labels):
            stats["last_in_P" if not P <= Y else "last_in_D"] += 1
            stats["longest_last"] = max(stats["longest_last"], len(u))
            stats["max_dimension"] = max(stats["max_dimension"], len(V))
            return u
        assert max(r) == 1 and len(Y) == len(X)
        if u and not include(V, tuple(a - b for a, b in zip(r, x))):
            continue
        for i, a in enumerate(T):
            row = [0] * n
            for s, m in enumerate(r):
                row[a[s]] += m
            pending.append((u + (i,), tuple(row)))
    raise AssertionError("the target has no avoidable point")


def two_sided(T, P, stats, boost=True, check_prefixes=()):
    n = len(T[0])
    Q = frozenset(range(n))
    p = len(P)
    N = n - p + 1
    boost = boost and N >= 3
    bound = tri(N) - 2 * boost

    def finish(y, reason):
        assert len(y) <= bound and not P <= run(Q, y, T), (T, P, y)
        stats[reason] += 1
        return y

    t = C = 0
    k = p
    v = w = ()
    D = P

    def extract(b):
        return b

    if boost:
        v = (next(i for i, a in enumerate(T) if len(set(a)) < n),)
        w = (next(i for i, a in enumerate(T) if not letter(P, a) <= P),)
        if not P <= run(Q, v, T):
            return finish(v, "boost_v")
        if not P <= run(Q, w, T):
            return finish(w, "boost_w")
        D = P | run(P, w, T)

        def extract(b, w=w):
            return b + w if not P <= run(Q, b + w, T) else b

        t = 1
        C = 1
        k = p + 1

    def grow(w, D, t, extract, g, j):
        Y = frozenset(i for i in Q if not run({i}, w, T) <= D)
        assert len(Y) >= g and len(D) == k
        _, a = path(P, Y, T)
        assert len(a) <= j
        u = a + w
        E = D | P | run(P, u, T)
        assert len(E) > len(D)
        if not D <= run(Q, u, T):
            y = extract(a)
            assert len(y) <= t + j
            return finish(y, "growth_early"), None, None

        def new(b):
            assert not E <= run(Q, b + u, T)
            if not D <= run(Q, b + u, T):
                stats["old_certificate"] += 1
                return extract(b + a)
            stats["transported_point"] += 1
            assert not P <= run(Q, b, T)
            return b

        stats["grew"] += 1
        return u, E, new

    while True:
        g = n - C - k
        j = N - g
        X = run(Q, v, T)
        W = run(Q, w, T)
        assert 0 <= g < N and 2 * t + C + 1 + 2 * boost <= tri(j)
        assert (
            len(v) <= t and len(w) <= t and len(X) <= n - C and len(D) >= k and k >= p
        )
        assert P <= D <= W
        for b in check_prefixes:
            if not D <= run(Q, b + w, T):
                y = extract(b)
                assert len(y) <= len(b) + t and not P <= run(Q, y, T)
                stats["prefix_check"] += 1
        if not P <= X:
            return finish(v, "direct_v")
        if g and (len(X) < n - C or len(W) < n - C):
            if len(X) >= n - C:
                v = w
                stats["copy"] += 1
            C += 1
            stats["free_C"] += 1
            continue
        if g and len(D) > k:
            k += 1
            stats["free_k"] += 1
            continue
        if g < 2:
            stats["gap_" + str(g)] += 1
            h = j if g else 0
            if g:
                w, D, extract = grow(w, D, t, extract, g, j)
                if D is None:
                    return w
            assert len(X) <= n - C <= len(D)
            assert 2 * t + C + 1 + h <= bound
            if len(X) < len(D):
                return finish(extract(v), "size_only")
            u = last(Q, X, T, w, D, P, stats)
            if not P <= run(X, u, T):
                return finish(v + u, "direct_last")
            y = extract(v + u)
            assert len(y) <= len(v + u) + t + h
            return finish(y, "certificate_last")
        l = j + 1
        A = {x: path({x}, P, T)[1] for x in X}
        Z = {x: u for x, u in A.items() if len(u) <= l}
        B = frozenset(Z)
        assert P <= B and len(B) >= k + 2
        hit = next((u for u in Z.values() if len(run(X, u, T)) < len(X)), None)
        if hit is None:
            stats["injective"] += 1
            w = v
            D = B
            k += 2

            def extract(b, v=v, Z=Z, B=B):
                d = min(B - run(Q, b + v, T))
                stats["source"] += 1
                return b + v + Z[d]

        else:
            stats["rank"] += 1
            w, D, extract = grow(w, D, t, extract, g, j)
            if D is None:
                return w
            v = v + hit
            C += 1
            k += 1
        t += l


def avoiding(T, P, stats, boost=True, full_checks=False):
    n = len(T[0])
    Q = frozenset(range(n))
    N = n - len(P) + 1
    if boost and N <= 2:
        # A deficient image containing P must equal P when N = 2.
        for i, a in enumerate(T):
            X = frozenset(a)
            if len(X) == n:
                continue
            if not P <= X:
                stats["small_one"] += 1
                return (i,)
            assert N == 2 and X == P
            for j, b in enumerate(T):
                if letter(P, b) != P:
                    stats["small_two"] += 1
                    return (i, j)
            break
        raise AssertionError("the target has no avoidable point")
    S = domain(P, T)
    m = n - len(S)
    G = frozenset(x for x in Q - S if domain({x}, T) & S)
    Z = frozenset(x for x in S if not domain({x}, T) & P)
    if G:
        stats["clear"] += 1
    if Z:
        stats["fixed"] += 1
    if Q - S - G:
        stats["outside"] += 1
    L = sorted(S)
    T0 = [tuple(L.index(x if x in Z else a[x]) for x in L) for a in T]
    P0 = frozenset(L.index(x) for x in P | Z)
    W = brute(T0).values() if full_checks else ()
    w = two_sided(T0, P0, stats, boost, W)
    assert not P <= run(S, w, T)
    a = ()
    while True:
        X = run(Q, a, T) & G
        if not X:
            break
        b = path(X, S, T)[1]
        assert len(b) <= len(G) - len(X) + 1 and len(run(X, b, T) & G) < len(X)
        a += b
    assert len(a) <= tri(len(G)) and not P <= run(Q, a + w, T)
    assert len(a + w) <= (limit(N) if boost else tri(N))
    return a + w


def check(T, stats, boost, allP=True, rng=None):
    n = len(T[0])
    Q = frozenset(range(n))
    tab = brute(T)
    A = [x for x in Q if not all(x in X for X in tab)]
    if not A:
        return 0
    qs = (
        range(1, 1 << n)
        if allP
        else {1 << x for x in A} | {rng.randint(1, (1 << n) - 1) for i in range(3)}
    )
    count = 0
    for mask in qs:
        P = frozenset(x for x in Q if mask >> x & 1)
        opt = min((len(y) for X, y in tab.items() if not P <= X), default=None)
        if opt is None:
            continue
        y = avoiding(T, P, stats, boost, full_checks=(n <= 4))
        assert len(y) >= opt and not P <= run(Q, y, T)
        N = n - len(P) + 1
        assert opt <= limit(N) and (not boost or len(y) <= limit(N))
        if N == 2:
            stats["tested_N2"] += 1
            if opt == 2:
                stats["sharp_N2"] += 1
        stats["excess"] += len(y) - opt
        stats["longest_total"] = max(stats["longest_total"], len(y))
        count += 1
    return count


def audit(boost):
    rng = Random(145145)
    for n in [2, 3, 4]:
        stats = Counter()
        c = m = 0
        letters = list(product(range(n), repeat=n))
        for a, b in combinations_with_replacement(letters, 2):
            c += check([a, b], stats, boost)
            m += 1
        print("boost", boost, "all", n, m, c, dict(stats), flush=True)
    stats = Counter()
    c = m = 0
    for n in range(5, 13):
        for _ in range(120):
            T = []
            for i in range(2 + rng.randrange(2)):
                a = list(range(n))
                rng.shuffle(a)
                for k in range(rng.randrange(1 + n // 3)):
                    a[rng.randrange(n)] = rng.randrange(n)
                T.append(tuple(a))
            c += check(T, stats, boost, False, rng)
            m += 1
        a = tuple(range(1, n)) + (0,)
        b = tuple(range(n - 1)) + (0,)
        c += check([a, b], stats, boost, False, rng)
        m += 1
    print("boost", boost, "random and classical", m, c, dict(stats), flush=True)


if __name__ == "__main__":
    audit(True)
