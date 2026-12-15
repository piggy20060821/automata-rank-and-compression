"""Exact supports for circular Boolean cuts. No floating point, solver or CAS.
Test ALL alphabets of cuts via union closure, not just individual aperiodic cuts.
Empty cuts add no nonconstant modes. The empty family cannot separate n>1 states.
"""
from itertools import product
from functools import lru_cache
from math import gcd, lcm, prod
from time import monotonic

@lru_cache(None)
def factors(n):
    powers = []
    p = 2
    while n > 1:
        if p*p > n:
            p = n
        t = 1
        while n % p == 0:
            n //= p
            t *= p
        if t > 1:
            powers.append((p, t))
        p += 1
    return tuple(powers)

@lru_cache(None)
def phi(d):
    return prod(q-q//p for p,q in factors(d))

@lru_cache(None)
def divisors(n):
    return tuple(d for d in range(1,n+1) if n%d==0)

def spectrum(n,A):
    """Exact squared DFT norm of each primitive order via divisibility inversion."""
    energy = {}
    for d in divisors(n):
        counts = [0]*d
        for x in A:
            counts[x%d] += 1
        e = d*sum(x*x for x in counts) - sum(energy[b] for b in divisors(d) if b<d)
        assert e >= 0
        energy[d] = e
    assert sum(energy.values())==n*len(A)
    return frozenset(d for d in energy if d>1 and energy[d])

def all_spectra(n):
    """Gray-code cut representatives with the last bit 0; complements are equivalent."""
    ds = divisors(n)
    counts = [[0]*d for d in ds]
    norms = [0]*len(ds)
    before = [[j for j in range(i) if d%ds[j]==0] for i,d in enumerate(ds)]
    out = set()
    for k in range(1,1<<(n-1)):
        bit = (k & -k).bit_length()-1
        delta = -1 if k >> (bit+1) & 1 else 1
        energy = []
        signature = []
        for i,d in enumerate(ds):
            r = bit%d
            norms[i] += d*(1 + 2*counts[i][r]*delta)
            counts[i][r] += delta
            e = norms[i]
            for j in before[i]:
                e -= energy[j]
            assert e >= 0
            energy.append(e)
            if d>1 and e:
                signature.append(d)
        out.add(frozenset(signature))
    if n<=12:
        other = {spectrum(n,[i for i in range(n) if a>>i&1]) for a in range(1,2**n-1)}
        assert out==other
    return out

def predicted(n):
    options = [[q,2*q] if p>2 and n%4==2 else [q] for p,q in factors(n)]
    return {frozenset(c) for c in product(*options)}

def regular_cost(n):
    return sum(phi(q) for _,q in factors(n))

def check(n):
    masks = all_spectra(n)
    unions = {frozenset()}
    for x in masks:
        unions |= {x|y for y in unions}
    separating = {y for y in unions if lcm(*y)==n}
    cost = lambda y:sum(map(phi,y))
    m = min(map(cost,separating))
    win = {y for y in separating if cost(y)==m}
    assert m==regular_cost(n) and win==predicted(n), (n,m,win,predicted(n))
    print(n,2**(n-1)-1,len(masks),len(unions),len(separating),n-1-m,
          sorted(tuple(sorted(t)) for t in win),flush=True)

def example(n, orders):
    result = []
    for p,q in factors(n):
        twisted = q not in orders
        # For untwisted length-one windows with q>=3 keep 0,1 outside.
        # For a twisted window take the interval ending at 0.
        k = q//p
        start = 1-k if twisted else (2 if k==1 and q>=3 else 0)
        A = [x for x in range(n) if (((x-start)%q<k) ^ (twisted and x%2==1))]
        assert spectrum(n,A)=={2,2*q} if twisted else spectrum(n,A)=={q}
        result.append(A)
    assert n==2 or any((0 in A)==(1 in A) for A in result)
    union = frozenset().union(*(spectrum(n,A) for A in result))
    assert union==orders and lcm(*union)==n
    return len(result)

if __name__=='__main__':
    print('n cuts_up_to_complement spectra unions separating max_dim extremal_orders')
    for n in range(2,21):
        check(n)
    c=sum(example(n,orders) for n in range(2,501) for orders in predicted(n))
    print('Constructions through n=500 checked, including parity twists. Letters:',c)
