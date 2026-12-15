"""Exact coefficient and support-graph checks. Only the Python standard library."""
from collections import Counter
from functools import cache
from itertools import product

def rem(coeffs, monic):
    a=list(coeffs)
    for i in range(len(a)-1,len(monic)-2,-1):
        c=a[i]
        if c:
            for j,m in enumerate(monic):
                a[i+1-len(monic)+j]-=c*m
    return a[:len(monic)-1]

@cache
def cycl(n):
    c=[-1]+[0]*(n-1)+[1]
    for i in range(1,n):
        if n%i: continue
        f=cycl(i); q=[0]*(len(c)-len(f)+1)
        for j in range(len(c)-1,len(f)-2,-1):
            q[j-len(f)+1]=z=c[j]
            for h,ch in enumerate(f):
                c[j-len(f)+h+1]-=z*ch
        assert not any(c)
        c=q
    return tuple(c)

def fourier_arrow(n,f,k,l):
    coeff=[0]*n
    for x in range(n):coeff[(k*x-l*f[x])%n]+=1
    return any(rem(coeff,cycl(n)))

def proper_closed_sets(n,fs):
    trans={k:{l for l in range(1,n) if any(fourier_arrow(n,f,k,l) for f in fs)}
           for k in range(1,n)}
    allk=set(trans)
    out=set()
    for k in range(1,n):
        seen={k}
        while True:
            nxt=seen.union(*(trans[x] for x in seen))
            if nxt==seen:break
            seen=nxt
        if seen!=allk: out.add(frozenset(seen))
    return out       # All proper cyclic-vector closures; arbitrary closed sets are their unions
def test_prime(p):
    affine={tuple((a*x+b)%p for x in range(p)) for a in range(p) for b in range(p)}
    for f in product(range(p),repeat=p):
        slopes={(f[x]-f[y])*pow(x-y,-1,p)%p for x in range(p) for y in range(x)}
        for k in range(1,p):
            for l in range(1,p):
                assert fourier_arrow(p,f,k,l)==(k*pow(l,-1,p)%p in slopes)
        assert f in affine or len(slopes)>=(p+3)//2
    return p**p
def test_folds(last_n):
    tested=0
    for n in range(4,last_n+1):
        for g in range(2,n):
            if n%g:continue
            t=tuple(x+1 if x%g==0 else x-1 if x%g==1 else x for x in range(n))
            b=tuple(int(x>=g) for x in range(n))
            assert len({b[b[x]] for x in range(n)})==1
            assert all(any((x<g)!=((x+d)%n<g) for x in range(n)) for d in range(1,n))
            W=frozenset(range(n//g,n,n//g))
            assert proper_closed_sets(n,[t,b])=={W},(n,g)
            tested+=1
    return tested
if __name__=='__main__':
    print('all maps at prime degrees',[(p,test_prime(p)) for p in (3,5)])
    print('all divisor folds for 4<=n<=32:',test_folds(32))
