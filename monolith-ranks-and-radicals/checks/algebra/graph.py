"""Right actions. Check the minimum ideal test and explicit graph representations.
All arithmetic in this file is over the integers.
"""
from itertools import product, combinations, permutations
from collections import Counter
from edges import words, compose, rank, product_matrix, trace_quotient

def check_tests(mon):
    n=len(mon[0])
    E=set()
    C=set()
    T=[]
    for m in mon:
        if len(set(m))!=2: continue
        x,y=sorted(set(m))
        E.update([(x,y),(y,x)])
        C.update(tuple(int(z==a) for z in m) for a in (x,y))
        T.append(m)
    H=[tuple(c[x]-c[y] for c in C) for x,y in E]
    assert all(map(any,H)) and all(map(any,zip(*H)))
    badrows=len(set(H))<len(E)
    badcols=len(set(zip(*H)))<len(C)
    def mul(x,y):
        z=compose(x,y)
        return z if len(set(z))>1 else None
    left={tuple(mul(y,x) for y in T) for x in T}
    right={tuple(mul(x,y) for y in T) for x in T}
    assert (len(left)<len(T))==badcols
    assert (len(right)<len(T))==badrows
    full,tr=trace_quotient(mon)
    assert (tr<full)==(badrows or badcols)
    return rank(H),badrows,badcols

def quasi(gen):
    n=len(gen[0])
    pairs=list(combinations(range(n),2))
    def closure(x,y):
        labels=list(range(n))
        todo=[(x,y)]
        for i,j in todo:
            a,b=labels[i],labels[j]
            if a==b: continue
            labels=[a if t==b else t for t in labels]
            todo.extend((f[i],f[j]) for f in gen)
        return {(i,j) for i,j in pairs if labels[i]==labels[j]}
    sigma=set(pairs)
    for x,y in pairs:
        sigma.intersection_update(closure(x,y))
        if not sigma:return
    if len(sigma)==len(pairs): return
    L=words(gen)
    if not {1,2}<=set(len(set(t)) for t in L): return
    if any(len(set(t))>1 and all(t[x]==t[y] for x,y in sigma) for t in L): return
    return L

def all_tables(n):
    count=Counter()
    cache={}
    classes=0
    for gen in product(product(range(n),repeat=n),repeat=2):
        L=quasi(gen)
        if not L:continue
        key=frozenset(L)
        if key not in cache:
            classes+=1
            data=check_tests(L)
            for p in permutations(range(n)):
                q=tuple(p.index(i) for i in range(n))
                cache[frozenset(compose(q,compose(f,p)) for f in L)]=data
        count[cache[key]]+=1
    print('n',n,'quasi-simple binary tables with ranks 1,2',sum(count.values()),
          'monoids up to relabelling',classes,'(dimension,row collision,column collision)',sorted(count.items()))

def graph(k,h,dihedral=False):
    n=k*h
    A=tuple((i+1)%n for i in range(n))
    B=tuple(k if i==1 else 0 for i in range(n))
    gen=(A,B,tuple((-i)%n for i in range(n))) if dihedral else (A,B)
    L=quasi(gen)
    assert L
    s=n-k
    assert check_tests(L)==(s,False,h==2)
    d=s+int(h==2)
    def represent(m):
        # Basis e_i-e_{k*(h-1)+i%k} for i<s followed by the extra coordinate if h=2.
        def delta(x,y):
            assert x%k==y%k
            return tuple(int(x==i)-int(y==i) for i in range(s))+(0,)*(d-s)
        rows=tuple(delta(m[i],m[s+i%k]) for i in range(s))
        if d==s:return rows
        if len(set(m))==n:
            return rows+((0,)*s+(1,),)
        if len(set(m))==1:
            return rows+((0,)*d,)
        u,v=sorted(set(m),key=m.count)
        assert m.count(u)==1
        return rows+(delta(u,v),)
    R={x:represent(x) for x in L}
    for x in L:
        for a in gen:
            assert product_matrix(R[x],R[a],1)==R[compose(x,a)]
    assert len(set(R.values()))==len(L)-n+1
    print('graph',k,h,'dihedral' if dihedral else 'cyclic','states',n,
          'quotient size',len(set(R.values())),'faithful degree',d)

if __name__=='__main__':
    for n in (3,4):all_tables(n)
    for k,h in ((2,2),(3,2),(4,2),(2,3),(3,3),(2,4)):
        for d in (False,True):graph(k,h,d)

