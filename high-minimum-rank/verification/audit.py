"""Independent checks with tuples, sets and integers only. Run with python3 -B audit.py."""
from itertools import product, combinations
from math import gcd

def check(x):
    if not x: raise ValueError("audit mismatch")

def act(A, w, x):
    for a in w: x=A[int(a)][x]
    return x

def image(A, w, S): return frozenset(act(A,w,x) for x in S)

def bfs(A,S,pre=False):
    s=frozenset(S)
    L=[s]
    D={s:""}
    for s in L:
        for j,a in enumerate(A):
            if pre:
                t=frozenset(i for i,y in enumerate(a) if y in s)
                w=str(j)+D[s]
            else:
                t=frozenset(a[x] for x in s)
                w=D[s]+str(j)
            if t not in D:
                D[t]=w
                L.append(t)
    return D

def strong(A):
    Q=range(len(A[0]))
    for x in Q:
        reached={x}
        L=[x]
        for y in L:
            for a in A:
                if a[y] not in reached:
                    L.append(a[y])
                    reached.add(a[y])
        if len(L)<len(Q):return False
    return True

def span(A):
    # Rational rank, using integer row operations.
    B={}
    for v in A:
        for j,row in sorted(B.items()):
            if v[j]:
                v=[row[j]*a-v[j]*b for a,b in zip(v,row)]
                g=gcd(*v)
                if g:v=[x//g for x in v]
        if any(v):
            B[next(j for j,x in enumerate(v) if x)]=v
    return len(B)

def cells(A):
    # Test directly for a minimum kernel by composing full transformations.
    identity=tuple(range(len(A[0])))
    L=[identity]
    H=set(L)
    for u in L:
        for a in A:
            v=tuple(a[x] for x in u)
            if v not in H:
                H.add(v)
                L.append(v)
    r=min(len(set(v)) for v in L)
    return {frozenset(x for x,t in enumerate(v) if t==y)
            for v in L if len(set(v))==r for y in set(v)}

def cheap_split(A,C):
    return any(all(f[i]!=f[j] or any(a[x]==a[y] for a in A)
               for (i,x),(j,y) in combinations(enumerate(C),2))
            for f in product(range(2),repeat=len(C)))

def trace_rank(A,D):
    Q=range(len(A[0]))
    return span([[int(x in I^J) for x in Q] for I,J in combinations(D,2)])

def test_action(A,verbose=False):
    Q=range(len(A[0]))
    n=len(Q)
    G=bfs(A,Q)
    r=min(map(len,G))
    F=[S for S in G if len(S)==r]
    B=cells(A)
    check(all(len(C&I)==1 for C in B for I in F))
    m=min(len(set(a)) for a in A)
    z=min(map(len,B))
    ok=any(cheap_split(A,C) for C in B)
    check((3*r<n and m>=3*r and z>2) or ok)
    if not ok:return (0,0,0,0,0,0)
    for k in range(n-r+1):
        check(min(len(w) for S,w in G.items() if len(S)<=n-k)<=k*k)
    total=trace_rank(A,F)
    tight=0
    for S,w in G.items():
        if len(S)==r:continue
        D=bfs(A,S)
        price=min(len(v) for T,v in D.items() if len(T)<len(S))
        f=total-trace_rank(A,set(image(A,w,I) for I in F))
        i=n-len(S)
        check(price<=f+1<=min(2*i+1,n))
        if price==2*i+1 and i:
            tight+=1
            if verbose:
                L=[' '.join(''.join(map(str,sorted(T))) for T,v in D.items() if len(v)==j)
                   for j in range(price)]
                print('tight',w,'rank',r,'dimensions',total,total-f,'layers',L,
                      'exit',next(v for T,v in D.items() if len(v)==price and len(T)<len(S)))
    return (int(n<=3*r),int(m<3*r),int(z<=2),int(ok),tight,
            int(min(len(G[S]) for S in F)==(n-r)**2))

def small(n):
    count=0
    rows=(0,)*6
    alphabet=list(product(range(n),repeat=n))
    for A in product(alphabet,repeat=2):
        if not strong(A): continue
        count+=1
        if all(len(set(a))==n for a in A): continue
        rows=tuple(a+b for a,b in zip(rows,test_action(A)))
    expected={2:(9,6,6,6,6,0,6),3:(296,270,270,30,270,48,54),
              4:(20958,1884,9828,1884,11028,0,456)}
    print('direct',n,count,rows)
    check((count,*rows)==expected[n])

def tight_family(r):
    n=3*r
    A=tuple((x+1)%n for x in range(n)),(r,*range(1,n))
    Q=range(n)
    p='1'+('0'*(n-1)+'1')*(r-1)
    T=image(A,p,Q)
    check(image(A,'10'*r+'0'*(2*r),Q)==T)
    check(T==set(Q)-{(-j)%n for j in range(r)})
    # A shortest exit is simple in the graph of sets at the same cardinality.
    L=[T]
    D={T:0}
    for S in L:
        if len(S)<len(T):
            check(D[S]==2*r+1)
            break
        for a in A:
            U=frozenset(a[x] for x in S)
            if U not in D:
                D[U]=D[S]+1
                L.append(U)
    else: raise ValueError("no exit")
    check(len(image(A,'0'*(2*r)+'1',T))==2*r-1)
    # One minimum-rank word with 3r-1 rotations and 2r folds.
    w='10'*(r-1)+'1'+'0'*(r+1)+'10'*(r-1)+'1'
    check(len(w)==5*r-1 and len(image(A,w,Q))==r)
    if r<=4:
        D=bfs(A,Q)
        check(min(map(len,D))==r)
        check(min(len(v) for S,v in D.items() if len(S)==r)==5*r-1)

def path(t,m):
    # Vertices 0..t of a path, local assignments to the incident edges.
    incident=lambda i: tuple(j for j in [i-1,i] if 0<=j<t)
    Q=[(i,xs) for i in range(t+1) for xs in product(range(m),repeat=len(incident(i)))]
    def one(state,j,op):
        i,xs=state
        look=dict(zip(incident(i),xs))
        if op==0:
            if j in look:look[j]=(look[j]+1)%m
            k=i
        else:
            k=2*j+1-i if look.get(j)==0 else i
            for h in [j-1,j+1]:look[h]=0
        return Q.index((k,tuple(look[l] for l in incident(k))))
    A=[tuple(one(x,j,op) for x in Q) for op in [0,1] for j in range(t)]
    check(strong(A))
    assignments={frozenset(Q.index((i,tuple(x[j] for j in incident(i))))
                           for i in range(t+1)) for x in product(range(m),repeat=t)}
    check(all(len(S)==t+1 and all(frozenset(a[x] for x in S) in assignments for a in A)
              for S in assignments))
    fixed=tuple(j for j in range(t,2*t) for _ in range(2))
    X=range(len(Q))
    check(len(image(A,fixed,X))==t+1)
    check(all(Q[act(A,fixed,x)][0]==i for x,(i,_) in enumerate(Q)))
    check(all(len(set(a))>=3*(t+1) for a in A))
    check(not set.intersection(*map(set,assignments)))
    for x,y in combinations(X,2):
        i,u=Q[x]
        j,v=Q[y]
        if i!=j: continue
        idx=next(h for h in range(len(u)) if u[h]!=v[h])
        h=incident(i)[idx]
        prefix=(h,)*((-u[idx])%m)+(t+h,)
        check(act(A,prefix+fixed,x)!=act(A,prefix+fixed,y))
    end=[x for x in X if Q[x][0]==0]
    check(len(end)==m and cheap_split(A,end))
    print('path',t,m,'n',len(Q),'r',t+1,'lowest letter rank',min(len(set(a)) for a in A))

if __name__=='__main__':
    for n in (2,3,4):small(n)
    A=tuple(tuple(map(int,w)) for w in ('432100','345021'))
    check(strong(A))
    print('six',test_action(A,True))
    for extra in (0,2):
        B=[tuple(map(int,w))+tuple(range(6,6+extra)) for w in ('120453','032141')]
        P=bfs(B,range(6+extra))
        c=[min(len(w) for S,w in P.items() if len(S)<=6+extra-i) for i in range(6)]
        check(c[4]==17 and min(map(len,P))==1+extra)
        print('Kari with additional fixed states',extra,c)
    for r in range(1,13): tight_family(r)
    print('exit 2r+1 for r=1..12 and full distances 5r-1 for r=1..4')
    path(11,2)
    path(5,3)
    print('verified')
