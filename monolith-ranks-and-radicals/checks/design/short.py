"""A compact independent certificate for the 43-point residual resolution."""
from itertools import combinations

fixed=[
 ((1,3,32),(6,15,26)),((1,19,22),(6,7,13)),((1,37,38),(2,7,15)),
 ((1,9,39),(3,6,28)),((1,17,27),(3,7,31)),((1,6,14),(2,12,29))]
seeds=[
 [(1,2,8),(21,22,28),(26,31,39),(10,33,42),(14,19,27),(17,32,36),(9,25,35),
  (6,29,38),(7,18,41),(11,16,24),(4,20,30),(3,5,34),(12,15,37),(13,23,40)],
 [(8,20,22),(2,24,42),(31,32,38),(7,30,39),(15,27,29),(21,33,35),(9,12,34),
  (19,37,40),(3,4,10),(1,11,28),(6,36,41),(16,17,23),(5,14,25),(13,18,26)]]

def move(t,m=1,a=0):
    return tuple(sorted((x*m+a)%43 for x in t))

def data():
    D=[pow(4,j,43) for j in range(7)]
    F=[[move(t,d) for t in S for d in D] for S in fixed]
    M=F+[[move(t,d) for t in S] for S in seeds for d in D]
    Y=sorted({move((0,1,7),x*x,y) for x in range(1,43) for y in range(43)})
    assert len(Y)==301 and len({p for t in Y for p in combinations(t,2)})==903
    star=[x for x in Y if 0 in x]
    cells=[star]+M
    assert sorted(t for C in cells for t in C)==Y
    assert all(sorted(z for t in C for z in t)==list(range(1,43)) for C in M)
    s=(0,1,7)
    u=move(s,9)
    assert u==(0,9,20) and len({move(s,pow(9,i,43)) for i in range(21)})==21
    swap={s:u,u:s}
    labels={move(T,1,1):swap.get(T,T) for T in star}
    b={}
    for C in cells:
        lab,=(labels[T] for T in C if T in labels)
        for T in C:b[T]=lab
    assert set(b.values())==set(star)
    assert len({b[b[T]] for T in Y})==1
    for i in range(1,43):
        assert {b[T] for T in Y if i in T}==set(star)
    f=tuple(star.index(move(t,9)) for t in star)
    g=tuple(star.index(b[move(t,1,1)]) for t in star)
    assert set(f)==set(g)==set(range(21))
    assert all(star[g[i]]==swap.get(T,T) for i,T in enumerate(star))
    reach={(0,1)}
    while True:
        new=reach|{(p[x],p[y]) for p in (f,g) for x,y in reach}
        if new==reach:break
        reach=new
    assert len(reach)==420
    return Y,cells,f,g

def multiply(u,v):
    f=0
    while v:
        h=v&-v
        f ^= u << (h.bit_length()-1)
        v ^= h
    return (f&((1<<43)-1))^(f>>43)

def det(M):
    # Subset DP for the determinant in characteristic two
    dp={0:1}
    for row in M:
        nxt={}
        for s,v in dp.items():
            for i,p in enumerate(row):
                if (s>>i)&1 or not p: continue
                t=s|(1<<i)
                nxt[t]=nxt.get(t,0)^multiply(v,p)
        dp=nxt
    return dp.get(127,0)

def binary_rank(Y,cells):
    # A second computation directly on the 301 by 301 binary matrix.
    ix={T:i for i,T in enumerate(Y)}
    piv={}
    for L in cells:
        for j in range(43):
            v=sum(1 << ix[move(T,1,j)] for T in L)
            while v:
                i=v.bit_length()-1
                if i not in piv:
                    piv[i]=v
                    break
                v^=piv[i]
    return len(piv)

def certificate(Y,cells):
    orbits=[]
    coords={}
    for t in Y:
        if t not in coords:
            for j in range(43):
                coords[move(t,1,j)]=(len(orbits),j)
            orbits.append(t)
    assert len(orbits)==7
    M=[]
    for L in cells:
        row=[0]*7
        for t in L:
            i,j=coords[t]
            row[i]^=1<<j
        M.append(row)
    choose=(0,7,8,9,10,11,12)
    D=det([M[i] for i in choose])
    assert D==0x6880b60a6f9
    assert multiply(D,0x1f1a5442cb7)==1
    rank=binary_rank(Y,[cells[i] for i in choose])
    assert rank==301
    return orbits,choose,hex(D),'inverse',hex(0x1f1a5442cb7),'direct binary rank',rank

if __name__=='__main__':
    Y,C,f,g=data()
    print('stars',C[0])
    print('local generators',f,g)
    print('seven orbits, rows, determinant',certificate(Y,C))
