"""Exact arithmetic on the full Fourier graph and checks on genuine words.
No numerical linear algebra or external dependencies. Run with Python 3.10+.
"""
from functools import cache
from itertools import product
from math import gcd,prod
from collections import Counter

def factors(n):
    out=[]
    d=2
    while d*d<=n:
        e=0
        while n%d==0:
            e+=1
            n//=d
        if e:
            out.append((d,e))
        d+=1
    if n>1:out.append((n,1))
    return out

def make(n,L):
    vals=[p**e for p,e in L]
    assert prod(vals)==n
    X=[tuple(i%v for v in vals) for i in range(n)]
    index={x:i for i,x in enumerate(X)}
    assert len(index)==n
    def key(g):
        return tuple(index[g(x)] for x in X)
    return [tuple((i+1)%n for i in range(n))],key

def lex(n):
    L=factors(n)
    F,key=make(n,L)
    for j,(p,a) in enumerate(L):
        for e in range(1,a+1):
            if len(L)==1 and e==1:continue
            m=p**(e-1)
            F.append(key(lambda x:x[:j]+(m*int(x[j]%m==0 and not any(x[j+1:])),)+(0,)*(len(L)-1-j)))
    if len(F)==1:F.append((0,)*n)
    return F

def quasi(p,a,Z):
    assert a>=2
    u=p**(a-1)
    L=Z+[(p,a)]
    n=u*p*prod(q**s for q,s in Z)
    F,key=make(n,L)
    for j,(q,b) in enumerate(Z):
        for e in range(1,b+1):
            m=q**(e-1)
            def step(x):
                val=int(x[j]%m==0 and not any(x[j+1:-1]) and x[-1]%u==0)
                return x[:j]+(val*m,)+(0,)*(len(Z)-j-1)+(x[-1],)
            F.append(key(step))
    for e in range(2,a):
        m=p**(e-1)
        F.append(key(lambda x:x[:-1]+(u*(x[-1]//u)+x[-1]%p+m*int(x[-1]%m==0),)))
    def cut(x):
        bit=not any(x[:-1]) if x[-1]%u==0 else x[-1]<u
        return (0,)*len(Z)+(int(bit)*u,)
    F.append(key(cut))
    return F

def pq(p,q):
    assert p>q
    F,key=make(p*q,[(p,1),(q,1)])
    F.append(key(lambda x:(2,int(x[0]==int(x[1]==0)))))
    return F

def simple(p,a,q):
    u=p**(a-1)
    F,key=make(u*p*q,[(p,a),(q,1)])
    for i in range(1,a):
        m=p**i
        F.append(key(lambda x:(x[0]//m*m+(m//p)*int(x[0]%(m*p)<m),x[1])))
    F.append(key(lambda x:(x[0],int(x[0]<u))))
    # The two small cuts give a simple action. Choose their phases for a square reset.
    for j,v,s in ((0,u*p,u),(1,q,1)):
        b=next((l for l in range(v) if ((-l)%v<s)==((1-l)%v<s)),0)
        F.append(key(lambda x:(int((x[j]-b)%v<s),)*2))
    return F

@cache
def cycl(n):
    c=[-1]+[0]*(n-1)+[1]
    for i in range(1,n):
        if n%i: continue
        f=cycl(i)
        q=[0]*(len(c)-len(f)+1)
        for j in range(len(c)-1,len(f)-2,-1):
            q[j-len(f)+1]=z=c[j]
            if z:
                for h,ch in enumerate(f):
                    c[j-len(f)+h+1]-=z*ch
        assert not any(c)
        c=q
    return tuple(c)

def nonzero(n,f,i,j):
    # coefficient for pullback from i to j
    a=[0]*n
    for x,y in enumerate(f):a[(i*y-j*x)%n]+=1
    c=cycl(n)
    for l in range(len(a)-1,len(c)-2,-1):
        z=a[l]
        if z:
            for k,b in enumerate(c):a[l-len(c)+k+1]-=b*z
    return any(a)

def graph(F):
    n=len(F[0])
    adj={i:{i} for i in range(1,n)}
    U=[d for d in range(1,n) if gcd(d,n)==1]
    for i in range(1,n):
        if n%i:continue
        for j in range(1,n):
            if j in adj[i]:continue
            if any(nonzero(n,f,i,j) for f in F[1:]):
                for a in U:adj[(a*i)%n].add((a*j)%n)
    for k in adj:
        for t in adj.values():
            if k in t:t.update(adj[k])
    J={i:{j for j in T if i not in adj[j]} for i,T in adj.items()}
    @cache
    def path(i):
        return (i,)+max([path(j) for j in sorted(J[i])],key=len,default=())
    seq=max([path(i) for i in adj],key=len)
    return tuple(n//gcd(n,i) for i in seq)

def check(F,kind,h=None,full=False):
    n=len(F[0]); head=F[0]
    assert head==tuple((i+1)%n for i in range(n))
    tau=prod(e+1 for _,e in factors(n))
    if tau>2:
        assert all(len(set(f))>1 for f in F)
        assert any(len({f[f[i]] for i in range(n)})==1 for f in F)
    divs=[d for d in range(2,n) if n%d==0 and all(
        g[(i+d)%n]%d==g[i]%d for g in F for i in range(n))]
    if kind=='simple':
        assert not divs
    if kind=='quasi':
        d=n//h
        assert d in divs and all(d%u==0 for u in divs)
        if full:
            # Direct inspection of every element of the transition monoid.
            G={tuple(range(n))}
            todo=list(G)
            for g in todo:
                if all(g[i]==g[(i+d)%n] for i in range(n)):
                    assert len(set(g))==1
                for a in F:
                    b=tuple(a[y] for y in g)
                    if b not in G:
                        G.add(b);todo.append(b)
            print('full quasi check',n,h,len(G),'maps')
        else:
            # Follow the quotient subsets reachable up to the first exceptional letter.
            assert all(len({g[(x+j*d)%n] for j in range(h)})==h
                       for g in F[:-1] for x in range(d))
            G={frozenset(range(d))};todo=list(G)
            b=F[-1]
            assert len(set(b))==2
            for X in todo:
                if all(len({b[(x+j*d)%n] for j in range(h)})==1 for x in X):
                    assert len({b[x] for x in X})==1
                for g in F[:-1]:
                    Y=frozenset(g[i]%d for i in X)
                    if Y not in G:
                        G.add(Y);todo.append(Y)
    orders=graph(F)
    if kind=='simple':
        assert len(orders)==tau-2,(n,kind,orders)
    elif kind=='all' or len(factors(n))==1 or tau==4:
        assert len(orders)==tau-1,(n,kind,orders)
    elif len(factors(n))==2 and any(a==1 for p,a in factors(n)):
        assert len(orders)>=tau-2,(n,kind,orders)
    return orders

if __name__=='__main__':
    counts=Counter()
    for n in list(range(2,51))+[54,60,63,64,70,72,75,80,81,84,90,96,100,105,108,120]:
        L=factors(n)
        seq=check(lex(n),'all')
        counts['all']+=1
        if n in (30,60,105,120):print('unrestricted',n,seq,flush=True)
        for j,(p,a) in enumerate(L):
            if a>=2:
                z=check(quasi(p,a,L[:j]+L[j+1:]),'quasi',p,n<=18)
                counts['quasi']+=1
                if n in (12,36,60,72,120):print('quasi',n,p,z,flush=True)
            other=L[:j]+L[j+1:]
            if len(other)==1 and other[0][1]==1:
                z=check(simple(p,a,other[0][0]),'simple')
                counts['simple']+=1
                if n in (12,24,48,54,96):print('simple',n,p,z,flush=True)
        if len(L)==2 and all(e==1 for _,e in L):
            p,q=L[1][0],L[0][0]
            z=check(pq(p,q),'quasi',q,n<=18)
            counts['quasi']+=1
    print('exact Fourier and action checks',dict(counts))
