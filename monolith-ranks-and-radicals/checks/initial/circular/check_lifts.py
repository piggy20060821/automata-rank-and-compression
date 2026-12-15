"""Exact tests for radical length and the paired lifting construction.
Use integer cyclotomic division, reachability, and on small instances rational traces.
"""
from itertools import product
from check_circular_spectra_su import fourier_arrow
from round17_radical_check import cycle, monoid, on_augmentation, span, product_span
from sympy import Matrix, zeros

def lifts(base, h, way):
    m=len(base[0]); n=m*h
    assert base[0]==cycle(m)
    keys=[cycle(n)]
    for g in base[1:]:
        keys.append(tuple(g[x%m]+m*(x//m) for x in range(n)))
    if way=='S':
        keys.append(tuple(int(x>=m) for x in range(n)))
    else:
        keys.append(tuple(m*int(x==1) for x in range(n)))
    assert len(set(keys[-1][x] for x in keys[-1]))==1
    assert all(len(set(t))>1 for t in keys)
    # Stable congruences are tested directly on the cycle.
    congr = [k for k in range(2,n) if n%k==0 and
             all(t[i]%k==t[(i+k)%n]%k for i in range(n) for t in keys)]
    assert not congr if way=='S' else (m in congr and all(m%k==0 for k in congr))
    return keys

def spectrum(keys):
    n=len(keys[0])
    assert keys[0]==cycle(n)
    Z=range(1,n)
    paths={(i,i) for i in Z}
    paths.update((i,j) for i in Z for j in Z if any(fourier_arrow(n,t,i,j) for t in keys[1:]))
    for k in Z:
        paths.update((i,j) for i in Z if (i,k) in paths for j in Z if (k,j) in paths)
    J={(i,j) for i,j in paths if (j,i) not in paths}
    A=J; dims=[len(paths)]
    while A:
        dims.append(len(A))
        A={(i,j) for i,k in A for l,j in J if k==l}
    return dims

def traces(keys, way, m):
    n=len(keys[0]); d=n-1
    elements=monoid(keys)
    if way=='T':
        for f in elements:
            same=all(f[x]==f[(x+m)%n] for x in range(n))
            assert same==(len(set(f))==1)
    basis=span([on_augmentation(t) for t in elements],d)
    vec=Matrix.hstack(*(b.reshape(d*d,1) for b in basis))
    trans=Matrix.hstack(*(b.T.reshape(d*d,1) for b in basis))
    radical=[sum((c*b for c,b in zip(v,basis)), zeros(d)) for v in (vec.T*trans).nullspace()]
    A=radical; dims=[len(basis)]
    while A:
        dims.append(len(A))
        A=product_span(A,radical,d)
    return dims

if __name__=='__main__':
    c=0; z=0
    for p,depth in [(2,5),(3,3),(5,2),(7,2)]:
        for i in range(1,depth):
            for steps in product('ST',repeat=i):
                keys=[cycle(p)]
                for j,w in enumerate(steps):
                    keys=lifts(keys,p,w)
                n=p**(i+1)
                dims=spectrum(keys)
                assert len(dims)==i+1
                if n<=9:
                    assert traces(keys,steps[-1],n//p)==dims
                    z+=1
                print(n,''.join(steps), dims,flush=True)
                c+=1
    # Additional mixed-prime bases with a previous nonconstant proper map.
    for m,h in [(4,2),(5,2),(6,2),(6,3),(10,2)]:
        for b in [tuple((x+1)%m if x==0 else x for x in range(m)),
                  tuple(int(x>=m//2) for x in range(m))]:
            G=[cycle(m),b]
            old=spectrum(G)
            for w in 'ST':
                keys=lifts(G,h,w)
                dims=spectrum(keys)
                d=m*(h-1)
                assert dims[0]==old[0]+d*d+(m-1)*d and len(dims)==len(old)+1
                print(m,h,w,old,'->',dims)
                c+=1
    print("Checked",c,"lifts, including",z,"full rational trace replays.")
