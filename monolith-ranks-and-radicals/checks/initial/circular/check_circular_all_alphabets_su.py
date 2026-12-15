"""Exhaust maximal letter sets that preserve each Fourier-coordinate subspace.
A contained alphabet has at least the same stable lines and congruences.
When the maximal alphabet has no stable lines or congruences it is realizable
and synchronizes, since all constant letters belong to it.
"""
from itertools import product
from check_circular_spectra_su import fourier_arrow

def check(n):
    low=tuple(range(1,n))
    full=(1<<(n-1))-1
    properties=[]
    for f in product(range(n),repeat=n):
        rows = tuple(sum(1<<(l-1) for l in low if fourier_arrow(n,f,k,l)) for k in low)
        blocked_congruences=set()
        for g in range(2,n):
            if n%g==0 and any(f[x]%g!=f[(x+g)%n]%g for x in range(n)):
                blocked_congruences.add(g)
        properties.append((f,rows,blocked_congruences))
    valid=[]
    integral=[]
    for mask in range(1,full):
        if mask.bit_count()<2:continue
        pres=[(f,rows,breaks) for f,rows,breaks in properties if not any(
            mask>>(k-1)&1 and bits&~mask for k,bits in zip(low,rows))]
        simple=all(any(g in breaks for _,_,breaks in pres) for g in range(2,n) if n%g==0)
        unlined=all(any(bits[k-1]&~(1<<(k-1)) for _,bits,_ in pres) for k in low)
        if simple and unlined:
            valid.append((mask,len(pres)))
            if any(1<len(set(f))<n for f,_,_ in pres):integral.append(mask)
    return valid,integral

if __name__=='__main__':
    for n in range(2,6):
        good,inter=check(n)
        assert not inter
        assert bool(good)==(n==5)
        print(n, 'suitable masks and number of their preserving maps', good, 'with any intermediate-rank letter',inter)
