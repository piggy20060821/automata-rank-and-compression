"""Independent integer replay of the endpoint game and the cover count."""
from itertools import combinations, product
from collections import Counter, deque
from math import isqrt
from random import Random
from pathlib import Path
from functools import lru_cache
stat=Counter()
rng=Random(113)

def run_table(rows,small=True):
    n=len(rows[0]); Q=frozenset(range(n)); alphabet=range(len(rows))
    paths=[]
    for p in range(n):
        words={p:()}
        q=deque([p])
        while q:
            x=q.popleft()
            for a in alphabet:
                y=rows[a][x]
                if y not in words:
                    q.append(y)
                    words[y]=words[x]+(a,)
        if len(words)<n:
            return
        paths.append(words)
    prev={(i,j):[] for i in range(n) for j in range(i+1,n)}
    prev[()]=[]
    for i,j in combinations(range(n),2):
        for a,row in enumerate(rows):
            x,y=sorted((row[i],row[j]))
            prev[(x,y) if x<y else ()].append(((i,j),a))
    q=deque([()]); merge={():()}
    while q:
        z=q.popleft()
        for v,a in prev[z]:
            if v not in merge:
                merge[v]=(a,)+merge[z]
                q.append(v)
    if len(prev)!=len(merge):
        return
    stat['s.c. sync']+=1
    @lru_cache(None)
    def act(w):
        v=tuple(range(n))
        for a in w:
            v=tuple(rows[a][x] for x in v)
        return v
    @lru_cache(None)
    def img(w):
        return frozenset(act(w))
    def d(x,y):
        if x==y:
            return 0
        return len(merge[min(x,y),max(x,y)])
    def active(w,h):
        Y=img(w)
        return frozenset(x for x in Y if any(x!=y and d(x,y)<=h for y in Y))
    def solve(p,v,h,k):
        # Every Y_i is an actual image. Its word is kept for the large-drop rule.
        r=len(img(v))
        seed=act(v)[p]
        fs=[v+paths[seed][i] for i in range(n)]
        Ys=[img(f) for f in fs]; L=max(map(len,fs))
        B=[]; past=set()
        for i,Y in enumerate(Ys):
            assert i in Y and len(Y)<=r
            B.append(Y-past)
            past.update(Y)
        assert past==Q and sum(map(len,B))==n
        # Check the ordered far-pair count for the actual threshold.
        C=min(d(p,y) for y in Q-{p})
        j=max(0,C-1-L-(n-1))
        e=max(r-len(Y)+sum(y!=x and d(x,y)<=j for y in Y) for Y in Ys for x in Y)
        if C>=1+L+n-1:
            for f,Y in zip(fs,Ys):
                for x in Y:
                    s=next(s for s in Q if act(f)[s]==x)
                    u=paths[p][s]
                    nxt=img(u+f)
                    assert x in nxt and all(d(x,y)>j for y in nxt-{x})
                    stat['nonvacuous local checks']+=1
        P=lambda i:sum(min(len(U),r-i+k) for U in B)
        res=[0]
        for a in range(1,r+1):
            res.append(res[-1]+P(a))
        assert 2*res[-1]+sum(len(U)**2 for U in B)+n<=2*(r+k)*n
        assert 2*res[-1]+2*j<=n*n+2*(e+k)*n
        potential=lambda a:res[a]+2*L*(a//k)
        W=2*len(v)+potential(r)
        official=h is None
        if official:
            h=W//2+n-1
        w=v
        stat['games']+=1
        while True:
            Y=img(w)
            A=active(w,h)
            a=len(A)
            assert 2*len(w)+potential(a)<=W
            if not a:
                if len(Y)==1:
                    assert len(w)>=C
                    stat['rank one']+=1
                else:
                    assert not official
                    assert h<len(w)+n-len(Y)+1
                    stat['resistant']+=1
                break
            assert a>=2
            u=next((f for f in fs if len(active(f+w,h))+k<=a),None)
            if u is not None:
                stat['bulk']+=1
                w=u+w
                continue
            S=frozenset(x for x in Q if act(w)[x] in A)
            assert all(len(Y0 & S)+k>=a for Y0 in Ys)
            assert all(len(U-S)<=min(len(U),r-a+k) for U in B)
            u=min((paths[p][x] for x in S),key=len)
            assert len(u)<=n-len(S)<=P(a)
            x=act(u+w)[p]
            assert x in A
            y=next(y for y in A if x!=y and d(x,y)<=h)
            stat['one path']+=1
            assert 2*len(u+w)<=W
            if x in active(u+w,h):
                y=next(y for y in img(u+w)-{x} if d(x,y)<=h)
                partner=next(i for i in Q if act(u+w)[i]==y)
                z=u+w+merge[min(x,y),max(x,y)]
                assert partner!=p and act(z)[p]==act(z)[partner]
                assert C<=len(z)<=W//2+h
                stat['collision']+=1
                break
            assert x in img(u+w) and y not in img(u+w)
            assert len(active(u+w,h))+2<=a
            stat['two retired']+=1
            w=u+w
        if official:
            assert C<=W+n-1

    by_set={Q:()}
    if small:
        q=deque([Q])
        while q:
            S=q.popleft()
            for a in alphabet:
                Y=frozenset(rows[a][x] for x in S)
                if Y not in by_set:
                    by_set[Y]=by_set[S]+(a,)
                    q.append(Y)
    else:
        for _ in range(18):
            w=tuple(rng.choice(alphabet) for _ in range(rng.randrange(1,n)))
            by_set.setdefault(img(w),w)
    seed=min((w for w in by_set.values() if len(w)<=n-1),key=lambda w:len(img(w)))
    for p in range(n):
        stat['points']+=1
        C=min(d(p,y) for y in Q-{p})
        assert C<=n*(n-1)//2
        assert (max(0,4*C+n*n-4*n))**2<=n*n*(5*n*n+8*n-20)
        assert C*(3*n-4)<=n*(n*n+2*n-5)
        for v in by_set.values():
            r=len(img(v));m=(r-1)//2
            assert C<=2*(len(v)+m*(n-1-m))+n-1
            if len(v)+n<=C:
                for y in img(v):
                    y0=next(x for x in Q if act(v)[x]==y)
                    u=paths[p][y0]
                    real_h=C-len(u)-len(v)-1
                    stat['positive path horizons']+=int(real_h>0)
                    for z in img(u+v)-{y}:
                        assert d(y,z)>real_h
        if small:
            h0=min(C-1,n-1)
            # Includes noncanonical cover seeds to test the cost recurrence.
            solve(p,seed,None,1)
            solve(p,(),h0,2)
        else:
            solve(p,seed,None,2)
            solve(p,(),C//2,1+(p%3))
            f=rng.choice(list(by_set.values()))
            solve(p,f,rng.randrange(1,n+1),rng.randrange(1,n+1))
    return True

def main():
    for n in range(2,5):
        cnt=0
        for rows in combinations(product(range(n),repeat=n),2):
            cnt+=1
            run_table(rows)
        print('n',n,'tables',cnt,'cumulative',dict(sorted(stat.items())),flush=True)
    for line in (Path(__file__).resolve().parent/'search.log').read_text().splitlines():
        if line.startswith('C '):
            rows=[tuple(int(x,16) for x in z) for z in line.split()[-1].split(',')]
            assert run_table(rows,False)
    print('checkpoint 111 winners included',dict(sorted(stat.items())),flush=True)
    for n in range(5,20):
        cycle=tuple((i+1)%n for i in range(n))
        assert run_table([cycle,tuple(range(n-1))+(0,)],False)
        for _ in range(10):
            x,y=rng.sample(range(n),2)
            b=list(range(n))
            rng.shuffle(b)
            b[x]=b[y]
            run_table([cycle,b],False)
    print('circular samples included',dict(sorted(stat.items())))
if __name__=='__main__':
    main()
