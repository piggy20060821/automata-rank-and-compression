"""Exact power-automaton checks of the general and transitive equality examples."""
from itertools import combinations
from math import gcd
from collections import deque

def images(F):
    start=frozenset(range(len(F[0])))
    distance={start:0}
    todo=deque([start])
    while todo:
        Y=todo.popleft()
        for f in F:
            Z=frozenset(f[y] for y in Y)
            if Z not in distance:
                distance[Z]=distance[Y]+1
                todo.append(Z)
    return (min(t for Y,t in distance.items() if len(Y)==1),
            {Y for Y in distance if 1<len(Y)<len(start)},set(map(len,distance)))

def dimension(F):
    # Generate the algebra on the augmentation by right multiplication with
    # the original letters. A full span modulo a prime certifies full rank
    # over the rationals, and hence over the complex numbers.
    n=len(F[0])
    p=1009
    size=(n-1)**2
    pivots={}
    queue=deque([tuple(range(n))])
    while queue:
        W=queue.popleft()
        v=[int(W[i]==j)-int(W[0]==j) for i in range(1,n) for j in range(1,n)]
        for i in range(size):
            c=v[i]%p
            if not c:continue
            if i in pivots:
                u=pivots[i]
                for j in range(i,size):v[j]=(v[j]-c*u[j])%p
            else:
                d=pow(c,-1,p)
                pivots[i]=[(d*x)%p for x in v]
                queue.extend(tuple(f[x] for x in W) for f in F)
                break
    return len(pivots)

def two(r,length):
    n=2*r-1
    a=[0]*n
    b=[1]*n
    for x in range(1,r):
        a[x]=x+r-1
        a[x+r-1]=1+x%(r-1)
        b[x if length==3 else x+r-1]=0 if x==1 else x
    F=[a,b]
    t,Y,ranks=images(F)
    assert t==length and len(Y)==2 and ranks=={1,r,n}
    if r<=6:assert dimension(F)==(n-1)**2

def stars(r,u):
    V=list(range(r+1));z=0
    E=list(combinations(V,2))
    n=len(E)
    label={e:i for i,e in enumerate(E)}
    star=lambda v:[i for i,e in enumerate(E) if v in e]
    F=[]
    for j in range(r):
        swap={j:j+1,j+1:j}
        F.append(tuple(label[tuple(sorted((swap.get(x,x),swap.get(y,y))))] for x,y in E))
    target=star(u)
    def colour(e):
        x,y=e
        if x==z:return r-1
        if y==r:return x-1
        return (x+y-2)*(r//2)%(r-1)
    b=tuple(target[colour(e)] for e in E)
    F.append(b)
    assert {b[j] for j in star(z)}=={target[-1]}
    assert all({b[j] for j in star(v)}==set(target) for v in V if v)
    t,Y,ranks=images(F)
    assert t==u+2 and ranks=={1,r,n}
    assert Y=={frozenset(star(v)) for v in V}
    if r==4:assert dimension(F)==(n-1)**2
    return t

if __name__=='__main__':
    for r in range(3,21):
        for t in (2,3):two(r,t)
    print('Two intersecting images at orders 2r-1, 3 <= r <= 20, both thresholds')
    print('Full augmentation matrix algebra certified modulo 1009 for the two versions through r=6')
    for r in range(4,17,2):
        print('Star action, rank',r,'states',r*(r+1)//2,'thresholds',[stars(r,u) for u in range(r+1)])
    print('Full augmentation matrix algebra certified for all five star examples with rank four')

