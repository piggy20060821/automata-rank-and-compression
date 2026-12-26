#!/usr/bin/env python3
"""Two independent exact distance checks and finite tests of the proof."""
from itertools import permutations,product
from collections import deque
from heapq import heappush,heappop
from random import Random

def machine(sig,Y,L):
    m=len(sig)
    D,T=20*m,18*m
    inv=[sig.index(i) for i in range(m)]
    n=L+2*D
    a,b=list(range(n)),list(range(n))
    G,O=L,L+D
    for i in range(L):
        a[i]=i+1
    for i in range(D):
        b[G+i]=G+(i+1)%D
        a[G+i]=O if i==T else 0
        b[O+i]=O+(i+1)%D
        a[O+i]=(0 if i-T in Y else O+inv[i-T]) if T<=i<T+m else O+i%m
    assert len(a)==len(b)==n and set(a)|set(b)<=set(range(n))
    return [a,b]

def inverse(t):
    n=len(t[0])
    rev=[[0]*n for _ in t]
    for r,a in zip(rev,t):
        for i,x in enumerate(a):r[x]|=1<<i
    return rev

def move(S,a):
    r=0
    while S:
        x=S&-S
        r|=a[x.bit_length()-1]
        S-=x
    return r

def bfs(start,end,act):
    seen={start}
    q=deque([(start,0)])
    while q:
        S,d=q.popleft()
        if end(S):return d
        for a in act:
            z=move(S,a)
            if z not in seen:
                seen.add(z)
                q.append((z,d+1))
    raise ValueError("unreachable")

def reverse_blocks(tab,i,L):
    # Weighted backward search on the raw transition table, immediately
    # after a gate. Every suffix test is restricted to Qa. Since b permutes Q,
    # no initial clocks are needed. No transition formula for anchor sets is used.
    a,b=tab
    D=(len(a)-L)//2
    H=sorted(set(a))
    assert b[i]==i
    index={v:j for j,v in enumerate(H)}
    pre=[]
    now=H[:]
    for _ in range(D):
        r=[0]*len(H)
        for j,x in enumerate(now):r[index[a[x]]]|=1<<j
        pre.append(r)
        now=[b[x] for x in now]
    assert now==H
    edges={}
    for d,p in enumerate(pre):
        edges.setdefault(tuple(p),d+1)
    s=1<<index[i]
    ds={s:1}
    todo=[(1,s)]
    while todo:
        d,S=heappop(todo)
        if ds[S]!=d:continue
        if S==0:return d
        for f,c in edges.items():
            z=move(S,f)
            if z not in ds or d+c<ds[z]:
                ds[z]=d+c
                heappush(todo,(d+c,z))
    raise ValueError("no avoidance from full transitions")

def entry(sig,Y):
    # Dijkstra on exact anchor sets between gates until the first missing q_0.
    # All larger clock runs have an equivalent shorter choice.
    m=len(sig)
    T=18*m
    full=(1<<m)-1
    keys=list(range(m))+list(range(T-m+1,T+m))
    def key(i):
        if i<T or i>=T+m:return 1<<(i%m)
        if i-T in Y:return 0
        return 1<<sig.index(i-T)
    block=[[key(i+e) for i in range(m)] for e in keys]
    Ybits=sum(1<<i for i in Y)
    ds={full:1}
    todo=[(1,full)]
    while todo:
        d,S=heappop(todo)
        if ds[S]!=d:continue
        if S==-1:return d
        for e,f in zip(keys,block):
            z=move(S,f)
            if e==T:
                z=(z|1) if S&Ybits else -1
            if z not in ds or d+e+1<ds[z]:
                ds[z]=d+e+1
                heappush(todo,(ds[z],z))
    raise ValueError("no avoiding word")

def strong(tab):
    n=len(tab[0])
    for t in [[[1<<j for j in a] for a in tab],inverse(tab)]:
        S=1
        while True:
            r=S|move(S,t[0])|move(S,t[1])
            if r==S:break
            S=r
        assert S.bit_count()==n

def pairs(tab):
    n=len(tab[0])
    rev=[[[] for _ in range(n)] for _ in tab]
    for t,r in zip(tab,rev):
        for i,y in enumerate(t):r[y].append(i)
    seen=bytearray(n*n)
    q=deque()
    for j in range(n):
        seen[j*n+j]=1
        q.append((j,j,0))
    while q:
        i,j,d=q.popleft()
        for a in rev:
            for x in a[i]:
                for y in a[j]:
                    f=x*n+y
                    if not seen[f]:
                        seen[f]=1
                        q.append((x,y,d+1))
    assert all(seen)
    return d

def good(V,sig,Y,depth):
    # Enumerate the reverse lists literally up to the harmless equivalence of
    # all residues with empty reading range and the same value modulo m.
    m=V*V
    ys=sum(1<<x for x in Y)
    sets={ys}
    for d in range(depth):
        nxt=set()
        for u in [*range(m),*range(17*m+1,19*m)]:
            read={i+u-18*m for i in range(m) if 18*m<=i+u<19*m}
            idx=[]
            for i in range(m):
                row=set(range(i//V*V,i//V*V+V))
                if row.isdisjoint(read):idx.append(1<<((i-u)%m))
                elif row<=read and sig[i] not in Y:idx.append(1<<((sig[i]-u)%m))
                else:idx.append(0)
            for x in sets:
                for c in range(m):
                    z=move((x<<c | x>>(m-c))&((1<<m)-1),idx)
                    if z==0:return d
                    nxt.add(z)
        sets=nxt
    return depth

def check(V,sig,Y,L,full=False,depth=1):
    m=V*V
    tab=machine(sig,Y,L)
    n=len(tab[0])
    strong(tab)
    p=pairs(tab)
    assert p<=L+78*m+1
    d=entry(sig,Y)
    rev=inverse(tab)
    obs=[reverse_blocks(tab,i,L) for i in range(L)]
    if V<=2:
        assert obs==[bfs(1<<i,lambda x:x==0,rev) for i in range(L)]
    assert obs==list(range(d,d+L))
    g=good(V,sig,Y,depth)
    assert (g+2)*(17*m+2)<=d
    assert obs[-1]<=2*V*(19*m+2)+18*m+L+1
    if full:
        rt=bfs((1<<n)-1,lambda x:x.bit_count()==1,[[1<<i for i in a]for a in tab])
        assert L*(18*m+1)<=rt<=1+20*m*m+L*(L+38*m)<=(n-1)**2
    return n,d,p,g

def main():
    for L in [1,3]:
        res=[]
        for a,b in product(permutations([0,1]),permutations([2,3])):
            for k in range(16):
                if k.bit_count()<2: continue
                res.append(check(2,a+b,{i for i in range(4) if k>>i&1},L,True,2))
        print('exhaustive m=4 L=%d, %d tables, (n,av0,pair_max,history_depth) min/max'%(
                    L,len(res)),[(min(r),max(r)) for r in zip(*res)],flush=True)
    r=Random(166)
    for V,num in [(3,12),(4,3)]:
        for t in range(num):
            m=V*V
            s=[i*V+j for i in range(V) for j in r.sample(range(V),V)]
            Y=set(r.sample(range(m),V+1))
            print('sample',V,t,s,sorted(Y),check(V,s,Y,2,False,2),flush=True)
    print('OK: reverse BFS (m=4), two weighted searches using opposite time directions, strong connectivity, all pair distances,')
    print('    enumeration of rounded histories to depth 2 and small full reset BFS.')

if __name__=='__main__':
    main()
