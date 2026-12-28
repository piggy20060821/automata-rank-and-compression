"""Exact independent verification. Run python3 -B audit.py."""
from fractions import Fraction as F
from collections import Counter
from itertools import product, permutations
from random import Random
stats=Counter()

def compose(u,v):
    return tuple(v[i] for i in u)

def station(T):
    d=len(T)
    A=[[T[i][j]-int(i==j) for i in range(d)]+[F(0)] for j in range(d-1)]
    A.append([F(1)]*(d+1))
    for j in range(d):
        p=next(i for i in range(j,d) if A[i][j])
        A[p],A[j]=A[j],A[p]
        A[j]=[v/A[j][j] for v in A[j]]
        for i in range(d):
            if i!=j:
                A[i]=[v-A[i][j]*w for v,w in zip(A[i],A[j])]
    pi=[row[-1] for row in A]
    assert sum(pi)==1 and min(pi)>0
    assert [sum(u*v for u,v in zip(pi,col)) for col in zip(*T)]==pi
    return pi

def menu(A):
    a=A[0]
    n=len(a)
    q=tuple(range(n))
    U={q:0}
    seq=[q]
    for u in seq:
        if U[u]<n-1:
            for v in A:
                z=compose(u,v)
                if z not in U:
                    U[z]=1+U[u]
                    seq.append(z)
    if any(len({u[i] for u in U})<n for i in q):
        return
    e=q
    for _ in q:
        e=compose(e,a)
    S=set(e)
    B=[]
    while S:
        i=min(S)
        C=[]
        while i in S:
            S.remove(i)
            C.append(i)
            i=a[i]
        assert i==C[0]
        B.append(C)
    d=len(B)
    law=Counter({u:F(1,2*len(U)) for u in U})
    for C,D in product(B,repeat=2):
        law[next(u for u in U if u[C[0]]==D[0])]+=F(1,2*d*d)
    T=[[sum(p*F(sum(e[u[i]] in D for i in C),len(C)) for u,p in law.items())
        for D in B] for C in B]
    assert min(map(min,T))>=F(1,2*d*d*n)
    pi=station(T)
    mu=[F(0)]*n
    for w,C in zip(pi,B):
        for i in C:
            mu[i]=w/len(C)
    R=Counter({q:F(1)})
    for C in B:
        P=Counter()
        for u,z in R.items():
            for _ in C:
                P[u]+=z/len(C)
                u=compose(u,a)
        R=P
    W=Counter()
    for u,p in law.items():
        for v,z in R.items():
            W[compose(compose(u,e),v)]+=p*z
    assert sum(W.values())==1 and all(W[compose(u,e)]>0 for u in U)
    for C,t in zip(B,T):
        row=[F(0)]*n
        for u,p in W.items():
            for i in C:
                row[u[i]]+=p/len(C)
        for j,D in enumerate(B):
            assert all(row[i]==t[j]/len(D) for i in D)
        assert sum(row[i] for i in set(e))==1
    check=[F(0)]*n
    for u,p in W.items():
        for i in q:
            check[u[i]]+=p*mu[i]
    assert check==mu
    return W,mu,B,e,T,pi

def reach(orig,moves):
    D={orig:0}
    Q=[orig]
    for x in Q:
        for f in moves:
            y=f[x]
            if y not in D:
                D[y]=D[x]+1
                Q.append(y)
    return D

def verify(A,allsets=True):
    cert=menu(A)
    if not cert:
        return
    W,mu,B,e,T,pi=cert
    n=len(e)
    sets=range(1<<n)
    Q=range(n)
    L=3*n
    adj=[[sum(1<<i for i in {b[x] for x in Q if S>>x&1}) for S in sets] for b in A]
    rev=[[sum(1<<i for i in Q if S>>b[i]&1) for S in sets] for b in A]
    D=reach(2**n-1,adj)
    r=min(i.bit_count() for i in D)
    stats['SC']+=1
    stats['1<r<n']+=1<r<n
    stats['cycles '+str(len(B))]+=1
    V=[sum((mu[i] for i in Q if S>>i&1),F(0)) for S in sets]
    bmask=[sum(1<<i for i in C) for C in B]
    cnt=[tuple((S&C).bit_count() for C in bmask) for S in sets]
    assert all(V[S]==sum(w*F(z,len(C)) for w,z,C in zip(pi,cnt[S],B)) for S in sets)
    samples=sets if allsets else [2**k-1 for k in range(n+1)]+[1<<i for i in Q]
    for S in samples:
        if not 0<V[S]<F(1,r):
            continue
        stats['light']+=1
        d=reach(S,rev)
        assert 0 in d
        cur=(V[S],S)
        j=0
        while cur[0]>0:
            val,Y=cur
            j+=1
            cur=min((V[y],y) for y,l in d.items() if l<=j*L)
            assert cur[0]<val
            stats['fall']+=1
            stats['fall to positive']+=cur[0]>0
            stats['longest chain']=max(stats['longest chain'],j)
            x=[F(z,len(C)) for z,C in zip(cnt[Y],B)]
            ave=sum(len(C)*sum(u*v for u,v in zip(row,x)) for C,row in zip(B,T))
            K=-((-2*ave)//1)
            gap=val-cur[0]
            assert K>0
            near=False
            for u in W:
                Z=sum(1<<i for i in Q if Y>>u[i]&1)
                assert d[Z]<=j*L and V[Z]>=cur[0]
                if K*V[Z]+2*gap*sum(cnt[Z])<=K*(val+gap):
                    assert V[Z]<=val+gap and sum(cnt[Z])<=K
                    near=True
                    break
            assert near
        assert all((cur[1]>>i)&1==0 for i in e)
    return r,min(l for i,l in D.items() if i.bit_count()==r)

if __name__=="__main__":
    for n in range(2,5):
        perms=list(permutations(range(n)))
        transforms=list(product(range(n),repeat=n))
        for a in transforms:
            if any(tuple(p.index(a[x]) for x in p)<a for p in perms):
                continue
            for b in transforms:
                verify([a,b])
        print('through n',n,dict(sorted(stats.items())),flush=True)
    for n in range(5,13):
        cycle=tuple((i+1)%n for i in range(n))
        defect=tuple(range(n-1))+(0,)
        assert verify([cycle,defect],n<=8)==(1,(n-1)**2)
    print('including C_5 to C_12',dict(sorted(stats.items())),flush=True)
    rng=Random(192)
    for n in range(5,9):
        for _ in range(10):
            a=list(range(n))
            rng.shuffle(a)
            b=[rng.randrange(n) for _ in a]
            verify([tuple(a),tuple(b)],n<=6)
    print('including seed 192',dict(sorted(stats.items())))
