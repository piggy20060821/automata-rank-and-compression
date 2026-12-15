"""Independent tests of the image-tree and physical length claims. Standard library only."""
from collections import deque
from itertools import product
from math import comb

def act(S, f):
    return frozenset(f[x] for x in S)

def threshold_dfa(keys, r, d):
    n = len(keys[0])
    allq = frozenset(range(n))
    dist = {allq:0}
    todo = deque([allq])
    while todo:
        S = todo.popleft()
        for f in keys:
            T = act(S,f)
            if T not in dist:
                dist[T] = dist[S]+1
                todo.append(T)
    assert all((len(S)-1)%(r-1)==0 for S in dist)
    mins = [min(cost for S,cost in dist.items() if len(S)<=n-k*(r-1)) for k in range(d+1)]
    edges = [S for S in dist if len(S)==r]
    # Connectivity plus the incidence edge count certifies the tree.
    live = {0}
    while True:
        add = set().union(*(E for E in edges if live.intersection(E)))
        if add<=live:
            break
        live.update(add)
    assert live==set(allq) and len(edges)==d and d*r==d+n-1
    # Check every reachable simultaneous pair of physical and auxiliary images.
    edges = frozenset(edges)
    reached = {(allq,edges)}
    todo = deque(reached)
    while todo:
        S,U = todo.popleft()
        assert len(S)==1+(r-1)*len(U)
        for f in keys:
            T = act(S,f)
            V = frozenset(A for E in U if len(A:=act(E,f))>1)
            assert V<=edges
            if (T,V) not in reached:
                reached.add((T,V))
                todo.append((T,V))
    assert all(cost<=comb(k+1,2) for k,cost in enumerate(mins))
    return mins,len(reached)

def star(r,d):
    # 0 is the common state. Then d successive packets, each of size r-1.
    x = list(range(1+d*(r-1)))
    a = [0 if i<r else i for i in x]
    keys = [tuple(a)]
    for j in range(d-1):
        a = x.copy()
        for c in range(r-1):
            k = 1+j*(r-1)+c
            a[k],a[k+r-1] = a[k+r-1],a[k]
        keys.append(tuple(a))
    return keys

def path(r,d,pivots):
    # Labelled r-edges in a chain with varied labels on attachment points.
    n = 1+d*(r-1)
    attach = 0
    edges = []
    for i in range(d):
        E = list(range(1+i*(r-1),1+(i+1)*(r-1)))
        E.insert(pivots[i],attach)
        attach=E[(pivots[i]+1)%r]
        edges.append(E)
    # Matrix units map exactly one edge by labels; the two sides go to its end labels.
    keys = []
    for i,E in enumerate(edges):
        P = [None]*n
        for j in range(i):
            for x in edges[j]: P[x] = pivots[i]
        for j in range(i+1,d):
            for x in edges[j]: P[x] = (pivots[i]+1)%r
        for c,x in enumerate(E): P[x]=c
        for F in edges:
            keys.append(tuple(F[p] for p in P))
    for i,E in enumerate(edges):
        for j in range(d):
            for k,F in enumerate(edges):
                image=tuple(keys[i*d+j][v] for v in F)
                assert image==tuple(edges[j]) if k==i else len(set(image))==1
    return keys

if __name__=="__main__":
    total=0
    for r in range(3,8):
        for d in range(1,13):
            times,size=threshold_dfa(star(r,d),r,d)
            assert times==[comb(i+1,2) for i in range(d+1)]
            total+=size
        print("r",r,"d=12 times",times)
    print("Star machines",60,"reachable simultaneous states",total)
    z=0
    for r,d in [(3,2),(3,3),(3,4),(4,3),(5,3)]:
        for piv in product(range(r), repeat=d):
            threshold_dfa(path(r,d,piv),r,d)
            z+=1
    print("Labelled paths",z)
