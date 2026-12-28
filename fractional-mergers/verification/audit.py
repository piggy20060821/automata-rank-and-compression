"""Independent finite checks using Python 3.10+ and the standard library.

All LP comparisons are over rational numbers. The finite checks supplement
the Lean proof. They do not establish any of the asymptotic results.
"""
from collections import deque
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb

def compose(x, y):
    return tuple(y[i] for i in x)

def distances(letters):
    identity = tuple(range(len(letters[0])))
    q = deque([identity])
    d = {identity:0}
    while q:
        x = q.popleft()
        for b in letters:
            z = compose(x,b)
            if z not in d:
                q.append(z)
                d[z] = d[x]+1
    return d

def strong(letters):
    for start in range(len(letters[0])):
        seen = {start}
        todo = [start]
        while todo:
            x = todo.pop()
            for b in letters:
                if b[x] not in seen:
                    seen.add(b[x])
                    todo.append(b[x])
        if len(seen) < len(letters[0]):
            return False
    return True

def prices(d, n, k):
    tests = tuple(combinations(range(n), k))
    costs = {}
    for f, v in d.items():
        hit = tuple(int(len({f[x] for x in X})==1) for X in tests)
        if any(hit):
            costs[hit] = min(v, costs.get(hit, v))
    assert (1,)*len(tests) in costs
    return sorted(costs.items())

def solve(cols):
    """Simplex on the packing dual, with a primal certificate from the slacks."""
    t, m = len(cols[0][0]), len(cols)
    a = [[F(y) for y in x] + [F(i==j) for j in range(m)] + [F(c)]
         for i,(x,c) in enumerate(cols)]
    a.append([F(-1)]*t+[F(0)]*(m+1))
    basis = list(range(t,t+m))
    while True:
        neg = [j for j in range(t+m) if a[-1][j] < 0]
        if not neg:
            break
        j = min(neg)
        _, _, r = min((a[i][-1]/a[i][j],b,i) for i,b in enumerate(basis) if a[i][j]>0)
        a[r] = [x/a[r][j] for x in a[r]]
        basis[r] = j
        for i in range(m+1):
            if i!=r and a[i][j]:
                a[i] = [x-a[i][j]*y for x,y in zip(a[i],a[r])]
    dual = [F(0)]*t
    for i,j in enumerate(basis):
        if j<t:
            dual[j] = a[i][-1]
    primal = a[-1][t:-1]
    # Check both certificates against the original matrix, independent of the pivot history.
    assert min(primal+dual) >= 0
    assert all(sum(primal[i]*cols[i][0][j] for i in range(m))>=1 for j in range(t))
    assert all(sum(y*z for y,z in zip(x,dual))<=c for x,c in cols)
    opt = sum(y*c for y,(_,c) in zip(primal,cols))
    assert opt == sum(dual) == a[-1][-1]
    return opt, primal, dual

def chain(n,k):
    U = [F(0)]*(n+1)
    for s in range(2,n+1):
        j = min(k,s)
        U[s] = max(U[t]+F(comb(s-t+1,j),comb(s,j)) for t in range(1,s-j+2))
    return U[n]

def all_actions(n):
    """One representative per orbit under letter exchange and state relabelling."""
    labels = tuple(range(n))
    maps = list(product(labels, repeat=n))
    conjugate = []
    for p in permutations(labels):
        inv = tuple(p.index(x) for x in labels)
        conjugate.append({f:compose(compose(p,f),inv) for f in maps})
    seen = set()
    for i, a in enumerate(maps):
        for b in maps[i:]:
            if (a,b) in seen:
                continue
            orbit = {(c[a],c[b]) for c in conjugate} | {(c[b],c[a]) for c in conjugate}
            seen.update(orbit)
            yield (a,b), len(orbit)
    assert len(seen) == n**(2*n)

def check_lps(n):
    counts = [0]*3
    solved = {}
    best = {}
    for letters, mult in all_actions(n):
        counts[0] += mult
        d = distances(letters)
        ts = [v for f,v in d.items() if len(set(f))==1]
        if not ts:
            continue
        T = min(ts)
        sc = strong(letters)
        counts[1] += mult
        counts[2] += mult*sc
        prev = 1
        for k in range(2,n+1):
            cols = tuple(prices(d,n,k))
            if cols not in solved:
                solved[cols] = solve(cols)
            opt, _, _ = solved[cols]
            assert prev <= opt <= T <= opt*chain(n,k)
            prev = opt
            for kind in (['all','strong'] if sc else ['all']):
                key = (k,kind)
                if key not in best or best[key]<T/opt:
                    best[key] = T/opt
        assert prev==T
    print('n =',n,'ordered pairs, synchronizing, strongly connected synchronizing:',*counts)
    print('exact maxima of T/F_k:', ', '.join(str(key)+' = '+str(x) for key,x in sorted(best.items())))
    print('distinct primal-dual checks:',len(solved))

def two_step():
    for n in range(3,9):
        letters = tuple(tuple((i+1)%n if x==i else i for x in range(n)) for i in range(n))
        d = distances(letters)
        assert strong(letters) and min(v for f,v in d.items() if len(set(f))==1)==2
        for k in range(2,n):
            opt, _, _ = solve(prices(d,n,k))
            assert opt == min(2,F(n,n-k))
    print('Two-step family with cyclic successor: all 2 <= k < n <= 8 passed')

def counter(M,L,B,A):
    def edge(i,b):
        if i>=M*L:
            if not b:
                return M*L
            return i+1 if i+1<M*L+B else 0
        x,j = divmod(i,L)
        y = (2*x+b)%M
        due = not b and j+1==L
        if due and y in A:
            return M*L
        return y*L+(0 if b or due else j+1)
    return tuple(tuple(edge(i,b) for i in range(M*L+B)) for b in range(2))

def shortest(letters):
    Q = frozenset(range(len(letters[0])))
    seen = {Q}
    todo = deque([(Q,0)])
    while todo:
        X,t = todo.popleft()
        if len(X)==1:
            return t
        for f in letters:
            Y = frozenset(f[i] for i in X)
            if Y not in seen:
                todo.append((Y,t+1))
                seen.add(Y)
    return None

def scheduled(M,L,j):
    # All short histories padded to exactly (j+1)L-1 bits. Ignore visits to helpers.
    histories = set()
    for bits in product(range(2),repeat=(j+1)*L-1):
        row = list(range(M))
        checked = [0]*M
        z = t = 0
        for b in bits:
            row = [(2*x+b)%M for x in row]
            z = 0 if b else z+1
            if z==L:
                assert len(set(row))==M
                checked = [a | (1<<i) for a,i in zip(checked,row)]
                t += 1
                z = 0
        assert t<=j
        histories.add(tuple(checked))
    return histories

def check_counters():
    tested = forced = covers = 0
    for M in (3,5,7):
        d = (M-1).bit_length()
        L = d+1
        schedules = {j:scheduled(M,L,j) for j in (1,2)}
        addresses = [[pow(2,L,M)*(2*(2**d*(4*x+1)+u)+1)%M for u in range(M)] for x in range(M)]
        assert all(sorted(a)==list(range(M)) for a in addresses)
        for B in (d+3, 2*L+5):
            n = M*L+B
            for mask in range(1,1<<M):
                A = {i for i in range(M) if mask>>i & 1}
                letters = counter(M,L,B,A)
                assert strong(letters)
                T = shortest(letters)
                assert T is not None
                tested += 1
                for j, histories in schedules.items():
                    if all(sum(not (x&mask) for x in path)>=2 for path in histories):
                        assert T >= (j+1)*L
                        forced += 1
                good = [0]*n
                for u in range(M):
                    word = [0,1]+[int(c) for c in format(u,'0'+str(d)+'b')]+[1]+[0]*L
                    f = tuple(range(n))
                    for b in word:
                        f = compose(f, letters[b])
                    assert len(word)==L+d+3
                    for i,y in enumerate(f):
                        if y==M*L:
                            good[i] |= 1<<u
                        else:
                            assert i<M*L and addresses[i//L][u] not in A
                for k in range(2,min(M,3)+1):
                    hit = min(sum(all(addresses[x][u] in A for x in X) for u in range(M))
                              for X in combinations(range(M),k))
                    if not hit:
                        continue
                    covers += 1
                    for S in combinations(range(n),k):
                        common = (1<<M)-1
                        for i in S:
                            common &= good[i]
                        assert common.bit_count() >= hit
                    assert T <= F((L+d+3)*M,hit)*chain(n,k)
    assert forced and covers
    print('Binary counters checked:',tested,'short-word lower certificates:',forced,
          'nonempty joint covers:',covers)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled.')
    for n in range(2,5):
        check_lps(n)
    two_step()
    check_counters()
    print('All independent finite checks passed.')
