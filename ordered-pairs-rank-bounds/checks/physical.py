"""Literal image search, independent of the polynomial and cut proofs.

For n<=4 every unordered pair of transformations with repetitions is tested.
All sets Y (not only reachable ones) and all compressible subsets X are
checked. A dynamic program minimizes the number of marks in Y over all
shortest compression paths and choices of marks. For the transport test
we use actual representatives of the shortest paths to images Y.
"""
from collections import deque, Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb, isqrt
from random import Random

def audit(alphabet, stats, examples, full=True):
    n=len(alphabet[0])
    Q=tuple(range(n))
    allQ=(1<<n)-1
    states=range(1<<n)
    pts=[tuple(i for i in Q if (s>>i)&1) for s in states]
    rank=[len(p) for p in pts]
    stats['automata']+=1
    def tab(f):
        out=[0]*(1<<n)
        for s in range(1,1<<n):
            out[s]=out[s&(s-1)]|(1<<f[(s&-s).bit_length()-1])
        return out
    arrays=[tab(f) for f in alphabet]
    go=list(zip(*arrays))
    # Actual image prices and one transformation for each reachable image.
    dist={allQ:0}
    maps={allQ:Q}
    queue=deque([allQ])
    while queue:
        x=queue.popleft()
        for i,y in enumerate(go[x]):
            if y not in dist:
                dist[y]=dist[x]+1
                maps[y]=tuple(alphabet[i][k] for k in maps[x])
                queue.append(y)
    minimum=min(rank[y] for y in dist)
    stats['synchronizing']+=int(minimum==1)
    is_sc=True
    for i in Q:
        R=1<<i
        while True:
            a=R
            for w in go[R]:
                a|=w
            if R==a:break
            R=a
        if R!=allQ:
            is_sc=False
            break
    stats['strongly connected']+=int(is_sc)
    # Reverse BFS for the very first drop, separately for each size.
    infinity=1<<30
    L=[infinity]*(1<<n)
    back=[[] for _ in states]
    queue=deque()
    for x in states:
        for y in go[x]:
            if rank[x]==rank[y]:
                back[y].append(x)
            elif L[x]!=1:
                L[x]=1
                queue.append(x)
    while queue:
        y=queue.popleft()
        for x in back[y]:
            if L[x]>L[y]+1:
                L[x]=L[y]+1
                queue.append(x)
    order=sorted((x for x in states if L[x]<infinity),key=L.__getitem__)
    if not order:return
    stats['compressible sets']+=len(order)
    pairs=[x for x in states if rank[x]==2]
    marks={}
    nexts={}
    for x in order:
        marks[x]=tuple(e for e in pairs if e&x==e and L[e]==L[x])
        assert marks[x] and L[x]<=comb(n-rank[x]+2,2)
        nexts[x]=[z for z in go[x] if L[z]==L[x]-1 and rank[z]==rank[x]]
        assert L[x]==1 or nexts[x]
    # Target truncation is tested even if no word of the exact rank exists.
    for target in (range(minimum,n+1) if full else [minimum]):
        f=[min(d for x,d in dist.items() if rank[x]<=max(b,target)) for b in range(n+1)]
        assert f[0]==f[target]
        for b in range(1,n+1):
            if f[b-1]==f[b]:continue
            sources=[x for x,d in dist.items() if d==f[b] and rank[x]==b]
            assert b>target and sources and f[b-1]-f[b]<=min(L[x] for x in sources)
            stats['positive prices']+=1
        if is_sc:
            for y,l in dist.items():
                c=n-rank[y]
                for a in range(c,n//2+1):
                    s=c
                    while s<a and f[n-s-1]-f[n-s]<=2*a+1:s+=1
                    assert f[n-s]<=l+n*(n+1)
                    for i in range(s,a):
                        assert f[n-i-1]-f[n-i]<=2*a*(s-c)+l+2*n+1
                        stats['cutoff comparisons']+=1
    for Y in (states if full else dist):
        r=rank[Y]
        if r<2:continue
        mins={}
        for x in order:
            b=rank[x]
            if b>r:continue
            m=min(int(e&Y==e) for e in marks[x])+min((mins[z] for z in nexts[x]),default=0)
            mins[x]=m
            saved=comb(r-b+2,2)-m
            assert L[x]+saved<=comb(n-b+2,2)
            stats['reservations']+=1
            if saved>0 and Y!=allQ:
                stats['proper positive savings']+=1
                if is_sc and Y in dist and 2<b<r and L[x]>=3:
                    height=max(L[e] for e in pairs if e&Y==e)
                    if height>=comb(r-b+2,2):
                        examples.setdefault('height',dict(alphabet=alphabet,Y=pts[Y],X=pts[x],
                            b=b,r=r,L=L[x],M=m,saving=saved,height=height))
        if not (is_sc and Y in dist):continue
        l=dist[Y]
        e=r-min(rank[z] for z,d in dist.items() if d<=3*l+n)
        B=2*l+n
        max_t=L[order[-1]]-1
        if max_t<B:continue
        v=tab(maps[Y])
        K=[max(sum(L[(1<<i)|(1<<j)]<=t or i==j for j in pts[Y]) for i in pts[Y])
           for t in range(max_t+1)]
        singles={i for i in Q if maps[Y].count(maps[Y][i])==1}
        for x in order:
            t=L[x]-1
            b=rank[x]
            if t<B or K[t]-K[t-B]>e:continue
            S=sum(1<<i for i in pts[Y] if v[1<<i]&v[x])
            assert rank[v[x]]==b and rank[S]+e>=b
            stats['calm labels']+=1
            if rank[x&Y]+e<b:
                stats['intersection too small']+=1
                examples.setdefault('label',dict(alphabet=alphabet,v=maps[Y],l=l,Y=pts[Y],
                      X=pts[x],S=pts[S],e=e,t=t,peak=K[t],previous=K[t-B]))
            for i in pts[S]:
                N={j for j in pts[Y] if i==j or L[1<<i|1<<j]<=t}
                assert len(N.difference(pts[S]))>=K[t]-2*e-1
                assert len(N.intersection(pts[S]))<=2*e+1
            # Check all old short pairs at once, stronger than old marks.
            if any(m&Y==m for m in marks[x]):
                mono=sum(m&Y==m and L[m]<=t and (m&S==m or not m&S) for m in pairs)
                assert 2*mono<=max(r-2*b,0)*max(r-b,0)+9*(e+1)*n
                stats['marked label tests']+=1
            k=isqrt((e+1)*n-1)+1
            if 2*b>=r+2*k:assert K[t]<=3*k
            for i in Q:
                N={j for j in Q if i==j or L[1<<i|1<<j]<=t-n}
                assert len(N)<=K[t]+e+n-r and len(N&singles)<=K[t]+e
                stats['individual degree tests']+=1

def run():
    examples={}
    for n in (2,3,4):
        stats=Counter()
        for f,g in combinations_with_replacement(product(range(n),repeat=n),2):
            audit((f,g),stats,examples)
        assert stats['automata']==comb(n**n+1,2)
        print('binary incl equal letters',n,dict(stats),flush=True)
    rng=Random(507120944)
    for n in range(5,10):
        stats=Counter()
        circle=tuple(range(1,n))+(0,)
        for letter in [tuple(range(n-1))+(0,)]+[tuple(rng.choices(range(n),k=n)) for i in range(115)]:
            audit((circle,letter),stats,examples,False)
        # Single collision letter and a cyclic permutation.
        for i,j in combinations(range(n),2):
            a=list(range(n));a[i]=j
            audit((circle,tuple(a)),stats,examples,False)
        print('sample and cyclic',n,dict(stats),flush=True)
    for name,x in examples.items():print(name,x,flush=True)
if __name__=='__main__':run()
