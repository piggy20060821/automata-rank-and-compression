"""Check the interval certificate, including the exact connection to physical subset images.

No external packages. Run with Python 3.10+. The independent check uses the
least family closed under all letter images, nonempty-overlap unions and
intersections. It computes shortest *physical* ranks by breadth first search.
"""
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb


def indices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b


@lru_cache(None)
def transitions(f):
    n = len(f)
    a = [0]*(1 << n)
    for s in range(1, len(a)):
        t = s & -s
        a[s] = a[s^t] | (1 << f[t.bit_length()-1])
    return tuple(a)


def triple_test(fs):
    n = len(fs[0])
    maps = tuple(map(transitions, fs))
    Q = range(n)
    full = (1 << n)-1
    T = [[full if x != y else 1 << x for y in Q] for x in Q]
    while True:
        old = [r.copy() for r in T]
        for x, y in combinations(Q, 2):
            r = T[x][y]
            for z in Q:
                r &= T[x][z] | T[z][y]
            T[x][y] = T[y][x] = r
            for f,a in zip(fs, maps):
                i,j = f[x],f[y]
                T[i][j] = T[j][i] = T[i][j] & a[r]
        if T == old:
            break
    assert all(T[x][y] >> x & 1 and T[x][y] >> y & 1 for x in Q for y in Q)
    return T


def closure(fs):
    n = len(fs[0])
    maps = tuple(map(transitions, fs))
    full = (1 << n)-1
    seen = set()
    waiting = [0,full]+[1 << x for x in range(n)]
    while waiting:
        s = waiting.pop()
        if s in seen:
            continue
        for a in maps:
            if a[s] not in seen:
                waiting.append(a[s])
        for t in seen:
            if s & t:
                if (s & t) not in seen:
                    waiting.append(s & t)
                if (s | t) not in seen:
                    waiting.append(s | t)
        seen.add(s)
    return frozenset(seen)


def verify_minimum(fs,F):
    n = len(fs[0])
    full = (1 << n)-1
    T = triple_test(fs)
    gap = min(s.bit_count() for s in F if s.bit_count() > 1)
    for x in range(n):
        for y in range(n):
            r = full
            for s in F:
                if s >> x & 1 and s >> y & 1:
                    r &= s
            assert r == T[x][y], (fs,x,y,r,T[x][y])
    assert gap == min(T[x][y].bit_count() for x,y in combinations(range(n),2))
    return gap


def physical(fs):
    n = len(fs[0])
    full = (1 << n)-1
    maps = tuple(map(transitions, fs))
    d = {full: 0}
    q = deque([full])
    while q:
        s = q.popleft()
        for f in maps:
            t = f[s]
            if t not in d:
                d[t] = d[s]+1
                q.append(t)
    costs = [min((v for s,v in d.items() if s.bit_count() <= i),default=None)
             for i in range(1,n+1)]
    return d,costs


def fibers(fs):
    n = len(fs[0])
    seen = {1<<x for x in range(n)}
    q = list(seen)
    while q:
        s = q.pop()
        for f in fs:
            b = sum(1<<x for x,y in enumerate(f) if s >> y & 1)
            if b and b not in seen:
                q.append(b)
                seen.add(b)
    return frozenset(seen)


def supports_tree(n,sets):
    """Kruskal maximum score. Each set can contribute at most its size minus one."""
    sets = [s for s in sets if s]
    need = sum(s.bit_count()-1 for s in sets)
    c = list(range(n))
    score = 0
    weighted = [(sum((s >> x & 1) and (s >> y & 1) for s in sets),x,y)
                for x,y in combinations(range(n),2)]
    for w,x,y in sorted(weighted,reverse=True):
        a,b = c[x],c[y]
        if a != b:
            score += w
            c = [a if z==b else z for z in c]
    assert score <= need
    return score == need


def check(fs):
    n = len(fs[0])
    F = closure(fs)
    h = verify_minimum(fs,F)
    d,t = physical(fs)
    assert d.keys() <= F
    if h >= 3 and t[0] is not None:
        for k in range(n):
            j = min((n-1)//(h-1), (k+h-2)//(h-1))
            assert t[n-k-1] <= comb(j+1,2)
    return h,t,d


def show(name,fs):
    n = len(fs[0])
    h,t,d = check(fs)
    it = supports_tree(n,d)
    ft = supports_tree(n,fibers(fs))
    print(f'{name:19s} n={n:2d} gap={h} rank-set={sorted({s.bit_count() for s in d})} '
          f'rt={t[0]} image-tree={it} fibre-tree={ft}')
    return h,t,it,ft


def blocks():
    # Three disjoint blocks of size 3, connected by the block rotation.
    # The second letter identifies matching points of blocks 0 and 1.
    # The third letter sends block 0 to the next position in that block
    # and is constant on the rest.
    return (tuple((x+3)%9 for x in range(9)),
            tuple(x-3 if 3<=x<6 else x for x in range(9)),
            tuple((x+1)%3 if x<3 else 0 for x in range(9)))


def sharp(d,h):
    n = 1+d*(h-1)
    def f(i,x):
        if not x:
            return 0
        j,k = divmod(x-1,h-1)
        if i==0:
            return x if j else 0
        j += (j==i-1)-(j==i)
        return 1+(h-1)*j+k
    return tuple(tuple(f(i,x) for x in range(n)) for i in range(d))


def main():
    for n in range(2,5):
        M=tuple(product(range(n),repeat=n))
        counts=Counter()
        for fs in combinations_with_replacement(M,2):
            h,t,d = check(fs)
            counts['all']+=1
            counts['sync']+=t[0] is not None
            if h>=3:
                counts['pass']+=1
                counts['pass_sync']+=t[0] is not None
            if not any(s.bit_count()==2 for s in d):
                counts['no_pair']+=1
        print('Two-letter tables',n,dict(sorted(counts.items())))
    for h in (3,4,5):
        for d in range(1,1+min(6,15//(h-1))):
            fs=sharp(d,h)
            gap,t,_=check(fs)
            assert gap==h
            assert all(t[len(t)-1-k]==comb(1+(k+h-2)//(h-1),2)
                       for k in range(len(t)))
    print('All ranks sharp for the centre and group examples tested.')
    eight = (tuple(range(1,8))+(0,), (0,0,1,0,3,3,1,3))
    assert show('Eight states',eight)[0]==2
    h,t,it,ft = show('Three blocks',blocks())
    assert h==3 and not it and not ft and t[0]==3
    print('All checks passed.')


if __name__ == '__main__':
    main()
