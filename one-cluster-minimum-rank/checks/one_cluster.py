"""Independent enumeration with actual transitions, using only the Python standard library."""
from collections import Counter, deque
from itertools import product
from random import Random

def step(U, a):
    out = 0
    while U:
        j = U & -U
        out |= 1 << a[j.bit_length()-1]
        U ^= j
    return out

def info(a):
    C=(1<<len(a))-1
    e=0
    while step(C,a)!=C:
        C=step(C,a)
        e+=1
    j=(C&-C).bit_length()-1
    seen=0
    while not (1<<j)&seen:
        seen|=1<<j
        j=a[j]
    return (C,e) if seen==C else None

def exact(letters):
    Q=(1<<len(letters[0]))-1
    paths={Q:()}
    queue=deque([Q])
    best=Q
    while queue:
        U=queue.popleft()
        if U.bit_count()<best.bit_count():
            best=U
        if best.bit_count()==1:
            break
        for k,a in enumerate(letters):
            V=step(U,a)
            if V not in paths:
                paths[V]=paths[U]+(k,)
                queue.append(V)
    return best.bit_count(),paths[best]

def check(letters,data):
    C,e=data
    m=C.bit_count()
    n=len(letters[0])
    q=n-m
    assert e<=q
    r,w=exact(letters)
    assert m%r==0 and 0<r<=m
    assert len(w)<=(n-r)**2
    if r==m:
        bound=e
    else:
        assert m>=2*r
        bound=e+(m-2*r)*(n+e)+r*(q+e)+r*(r+1)//2
        assert bound==(n-r)**2-r*(r-1)//2-q*(q-1)-(q-e)*(m-r+1)
    assert len(w)<=bound
    return r,len(w),bound

def exhaustive(n):
    # For each isomorphism type of a one-cluster map, one representative suffices:
    # cycle 0 ... m-1 in order, remaining points in nondecreasing height.
    # We retain duplicates, with free choice of any lower-index parent.
    table=list(product(range(n),repeat=n))
    reps=Counter()
    count=Counter()
    for m in range(1,n+1):
        for forest in product(*(range(j) for j in range(m,n))):
            a=tuple(range(1,m))+(0,)+forest
            data=info(a)
            assert data and data[0].bit_count()==m
            reps[m]+=1
            for b in table:
                r,l,cap=check((a,b),data)
                count['tested']+=1
                count['minimum>1']+=r>1
                count['active-rank>1']+=1<r<m
                count['equality']+=l==cap
                if r<m:
                    count['largest']=max(l,count['largest'])
    print('n',n,'first-map listings',sum(reps.values()),dict(count),flush=True)
    return count['tested']

def structured(seed=176, trials=400):
    gen=Random(seed)
    hist=Counter()
    for _ in range(trials):
        r=gen.choice((2,3,4))
        K=gen.choice((2,3,4))
        m=K*r
        n=m+gen.randrange(4)
        a=tuple(range(1,m))+(0,)+tuple(gen.randrange(j) for j in range(m,n))
        # Extend the colour map to the forest so a acts by rotating the r colours.
        col=[j%r for j in range(m)]
        for j in range(m,n):
            col.append((col[a[j]]-1)%r)
        letters=[a]
        for _ in range(gen.randrange(1,4)):
            p=list(range(r))
            gen.shuffle(p)
            letters.append(tuple(gen.choice([z for z in range(n) if col[z]==p[col[j]]])
                                 for j in range(n)))
        rho,l,cap=check(letters,info(a))
        assert rho>=r
        hist['tested']+=1
        hist['active']+=rho<m
        hist['trees, K>=3']+=n>m and m>=3*rho
        hist['largest']=max(hist['largest'],l)
    print('structured',seed,dict(hist),flush=True)

def show(letters):
    data=info(letters[0])
    assert data
    r,l,cap=check(letters,data)
    print('example',letters, 'm',data[0].bit_count(),'e',data[1], 'r',r,
          'optimum',l,'word',''.join(chr(97+k) for k in exact(letters)[1]),'bound',cap)

if __name__=='__main__':
    print('exhaustive listings, up to 5 states',sum(exhaustive(i) for i in range(1,6)),flush=True)
    structured()
    show(((1,2,3,4,5,0),(0,1,2,3,4,1)))
    show(((1,2,3,4,5,0,0),(0,1,2,3,4,1,6)))
    show(((1,2,3,4,5,0),(0,2,1,0,5,4)))
