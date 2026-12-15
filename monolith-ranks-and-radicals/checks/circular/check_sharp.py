"""Audit the rank theorem by integer arithmetic and actual transition tables."""
from collections import Counter
from itertools import permutations, combinations
from math import gcd

def independent(rows):
    basis={}
    for v in rows:
        while True:
            k=next((i for i,x in enumerate(v) if x),None)
            if k is None:break
            if k not in basis:
                basis[k]=v
                break
            t=basis[k]
            v=[x*t[k]-y*v[k] for x,y in zip(v,t)]
            d=gcd(*v)
            if d>1:v=[x//d for x in v]
    return len(basis)

def eight():
    a=(1,2,3,4,5,6,7,0)
    b=(0,0,1,0,3,3,1,3)
    monoid={tuple(range(8)):''}
    queue=list(monoid)
    for f in queue:
        for letter,z in [('a',a),('b',b)]:
            g=tuple(z[x] for x in f)
            if g not in monoid:
                queue.append(g)
                monoid[g]=monoid[f]+letter
    sizes=Counter(len(set(m)) for m in monoid)
    assert sizes=={8:8,3:192,1:8}
    assert min((len(w),w) for m,w in monoid.items() if len(set(m))==1)==(2,'bb')
    dim=independent([int(f[i]==j)-int(f[0]==j) for i in range(1,8) for j in range(1,8)]
                    for f in queue)
    assert dim==49
    line=(0,1,3)
    restrictions=[tuple(b[(i+y)%8] for y in line) for i in range(8)]
    assert set(restrictions)==set(permutations(line))|{(0,0,0),(3,3,3)}
    print('Eight-state transition monoid',len(queue),sorted(sizes.items()),'threshold 2, dimension',dim)
    print('Restrictions',restrictions)

def sets(r):
    """Every orbit under translation has exactly one representative containing 0,1."""
    n=r*r-1
    H=set(range(0,n,r+1))
    # Take one point from all but one of the r+1 cosets of H.
    for omit in range(2,r+1):
        classes=[i for i in range(2,r+1) if i!=omit]
        def extend(y,used):
            if len(y)==r:
                yield y
                return
            i=classes[len(y)-2]
            for x in range(i,n,r+1):
                dif={(x-t)%n for t in y}|{(t-x)%n for t in y}
                if len(dif)!=2*len(y) or not dif.isdisjoint(used):continue
                yield from extend(y+(x,),used|dif)
        yield from extend((0,1),H|{1,n-1})

def verify_set(r,Y):
    n=r*r-1
    H=set(range(0,n,r+1))
    assert len(Y)==r
    dif=Counter((x-y)%n for x in Y for y in Y if x!=y)
    assert dif=={d:1 for d in range(n) if d not in H}
    b=[None]*n
    for i,h in enumerate(sorted(H)):
        for x in Y:
            assert b[(x+h)%n] is None
            b[(x+h)%n]=Y[i]
    short=[j for j,v in enumerate(b) if v is None]
    assert {(t-short[0])%n for t in short}==H
    for t in short:b[t]=Y[-1]
    assert len({b[b[t]] for t in range(n)})==1 and len(set(b))==r
    perm=[]
    for t in range(n):
        p=tuple(b[(x+t)%n] for x in Y)
        if t in H:assert len(set(p))==1
        else:
            assert set(p)==set(Y)
            perm.append(p)
    for i,j in combinations(range(r),2):
        assert {(p[i],p[j]) for p in perm}==set(permutations(Y,2))
    # Gram matrix of the translates has the stated diagonal and off-diagonal values.
    assert all(len(set(Y)&{(x+t)%n for x in Y})==
               (r if t==0 else 0 if t in H else 1) for t in range(n))
    # Shift the output rather than the input, and do BFS on the concrete images.
    lengths=[]
    for shift in range(r+1):
        a=tuple((x+1)%n for x in range(n))
        c=tuple((x-shift)%n for x in b)
        init=frozenset(range(n))
        layer={init:0}
        queue=[init]
        for E in queue:
            if len(E)==1:
                lengths.append(layer[E])
                break
            for letter in (a,c):
                D=frozenset(letter[x] for x in E)
                assert len(D) in (n,r,1)
                if D not in layer:
                    layer[D]=layer[E]+1
                    queue.append(D)
    assert lengths==list(range(2,r+3)),lengths
    return tuple(b)

def count_check(upto):
    """Independently check the numerical part using only necessary fibre constraints."""
    tested=0
    for r in range(3,upto+1):
        R=r*(r-1)
        for m in range(1,r):
            n=R+m
            for h in range(1,r):
                # Number of monochromatic translates from the incidence identity.
                total=n-r*h
                if h<r-1:
                    # At least one fibre must have a mono line. Test endpoints of
                    # every possible interval of fibre sizes below the lower bound.
                    low=r
                    high=min(R-h,n-(r-1)*h)
                    if low<=high:
                        for a in {low,high}:
                            assert a*(a-1)<R*(a-h)
                    if n>=R+1+(r-2)*h:
                        assert m==r-1 and h==1 and n-(r-1)*h==R
                        # At least two singleton colours and r rainbow translates.
                        assert r-1>=2 and r*h>1
                else:
                    assert total==m<r
                    if n-1-R >= h-1:assert m==r-1
                tested+=1
    print('Numerical checks through r',upto,'triples',tested)

if __name__=='__main__':
    eight()
    for r in range(3,11):
        examples=list(sets(r))
        for Y in examples:verify_set(r,Y)
        assert bool(examples)==(r not in [6,10])
        print('r',r,'n',r*r-1,'normalized sets',len(examples),'first',examples[:1],flush=True)
    count_check(128)
    print('Shifted binary reset thresholds 2 through r+2 checked by BFS on all displayed sets.')
