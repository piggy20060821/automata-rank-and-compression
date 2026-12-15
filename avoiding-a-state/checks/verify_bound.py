"""Executable witness version of the two-word argument. Small-alphabet tests only."""
from collections import Counter, deque
from itertools import combinations, product
from math import log1p, log
from pathlib import Path

stats = Counter()
def budget(N):
    return 2*N*N*(1-log(2))+N+2

def machine(rows):
    n = len(rows[0])
    Q = frozenset(range(n))
    A = range(len(rows))
    def run(x,w):
        for a in w:
            x = rows[a][x]
        return x
    def go(S,w):
        return frozenset(run(x,w) for x in S)
    def subsets(S):
        d = {S: ()}
        q=deque([S])
        while q:
            X=q.popleft()
            for a in A:
                Y = go(X,(a,))
                if Y not in d:
                    d[Y] = d[X]+(a,)
                    q.append(Y)
                    yield Y, d[Y]
    def steer(X,good):
        done = {x: () for x in X}
        queue = deque(X)
        while queue:
            x = queue.popleft()
            if good(x):
                return done[x]
            for a in A:
                y = rows[a][x]
                if y not in done:
                    done[y] = done[x]+(a,)
                    queue.append(y)
        return None
    def forward(P):
        seen = set(P)
        q = deque(P)
        while q:
            x = q.popleft()
            for a in A:
                y = rows[a][x]
                if y not in seen:
                    seen.add(y)
                    q.append(y)
        return frozenset(seen)
    def find(P):
        S = forward(P)
        m = n-len(S)
        G = S | {x for x in Q-S if not (forward({x}) & S)}
        z = ()
        while go(Q,z)-G:
            Y = go(Q,z)-G
            a = steer(Y, G.__contains__)
            assert len(a) <= m-len(Y)+1
            z += a
        stats['out.' + ('paid' if z else 'free')] += 1
        assert 2*len(z) <= m*(m+1)
        N = len(S)-len(P)+1
        def finish(x):
            assert len(x) <= budget(N)
            assert not P <= go(S,x)
            assert not P <= go(Q,z+x)
            return z+x
        def forced(w):
            return frozenset().union(*(go(P,w[i:]) for i in range(len(w)+1)))
        v = w = ()
        r,k = len(S),len(P)
        s=t=0
        while True:
            j=N-r+k
            b=t-s
            assert 0<=b<=2*N and 1<=j<=N
            assert len(v)<=s and len(w)<=t and len(forced(w))>=k
            assert t<=N*j+b-N*N*log1p((N*j+b)/(N*N))+1e-8
            Y = go(S,v)
            if not P <= Y:
                stats['already'] += 1
                return finish(v)
            assert len(Y)<=r
            if r==k or b>=N:
                if len(Y)==r:
                    a=next(a for X,a in subsets(Y) if len(X)<r or not P<=X)
                    assert len(a)<=N
                    v+=a
                s+=N
                r-=1
                stats['shrink'] += 1
                if r<k:
                    assert s+t <= budget(N)
                    for i in range(len(w)+1):
                        if not P <= go(S,v+w[:i]):
                            stats['finish'] += 1
                            return finish(v+w[:i])
                    raise AssertionError('no prefix missed')
            elif len(go(S,w))<r:
                v,s=w,t
                r-=1
                stats['reuse'] += 1
            else:
                T=forced(w)
                if len(T)==k:
                    a=steer(P,lambda x:run(x,w) not in T)
                    assert 0<len(a)<=j
                    w=a+w
                    stats['prepend'] += 1
                else:
                    stats['slack'] += 1
                t+=j
                k+=1
    best = [None]*n
    for X,v in subsets(Q):
        for x in Q-X:
            if best[x] is None:
                best[x] = len(v)
    def verify(P):
        opt = min((best[x] for x in P if best[x] is not None),default=None)
        stats['tests'] += 1
        if opt is None:
            return None
        v = find(P)
        N = n-len(P)+1
        assert opt <= len(v) <= budget(N) and not P <= go(Q,v)
        stats['verified'] += 1
        stats['extra'] += len(v)>opt
        return opt,len(v)
    return verify,best

def small():
    for n in range(1,5):
        choices = list(product(range(n),repeat=n))
        tables = [choices*2] if n==1 else combinations(choices,2)
        sets = [frozenset(x for x in range(n) if bits>>x&1) for bits in range(1,1<<n)]
        maxima = [0,0]
        for tab in tables:
            stats['tables']+=1
            verify, _ = machine(tab)
            for P in sets:
                val=verify(P)
                if val:
                    maxima=list(map(max,maxima,val))
        print('n',n,'max optimum, max constructed',maxima,'cumulative',dict(sorted(stats.items())),flush=True)
def winners():
    # Independent full subset BFS on each row reported by the queue searches.
    used=0
    for fn in sorted(Path(__file__).parent.glob('queue*.log')):
        lines=fn.read_text().splitlines()
        for i in range(0,len(lines),5):
            args=lines[i].split()
            par=dict(zip(args[::2],map(int,args[1::2])))
            m,L,n=(par[k] for k in ('m','L','n'))
            for line in lines[i+1:i+5]:
                tag,letters,*where=line.split()
                rows=[]
                for a in letters.split(','):
                    r=[int(x,16) for x in a]
                    rows.append(r[:m]+list(range(m+1,n))+r[m:])
                verify,best=machine(rows)
                vals=[]
                for p in range(n):
                    vals.append(verify({p}))
                if tag=='A': assert max(best)==par['A']==best[int(where[1])]
                if tag=='P': assert best[m]==par['port']
                # First merge of each starting state, with any partner.
                q=deque((x,y) for x in range(n) for y in range(x+1,n))
                pairs=list(q)
                prev={xy:[] for xy in pairs+[()]}
                for x,y in pairs:
                    for r in rows:
                        u,v=sorted([r[x],r[y]])
                        prev[(u,v) if u!=v else ()].append((x,y))
                q=deque([()])
                dist={():0}
                while q:
                    v=q.popleft()
                    for b in prev[v]:
                        if b not in dist:
                            dist[b]=dist[v]+1
                            q.append(b)
                assert len(dist)==len(pairs)+1
                cs=[min(dist[xy] for xy in pairs if x in xy) for x in range(n)]
                if tag=='C': assert max(cs)==par['C']==cs[int(where[1])]
                if tag=='M':
                    assert max(min(a,b) for a,b in zip(best,cs))==par['min']
                assert max(best)<=par['A'] and max(cs)<=par['C']
                used+=1
    print('Queue rows replayed, repetitions included',used,'cumulative',dict(sorted(stats.items())))
if __name__=='__main__':
    small()
    winners()
