"""Rebuild amplified alphabets from word tables and rational trace computations.
Run from the checks directory with Python and SymPy. Only the argument "direct"
also recomputes the augmented algebra from scratch by rational word matrices.
"""
from collections import deque,Counter
from itertools import product
from math import gcd,lcm
import sys
from sympy import Matrix, zeros
from heights import factors,nonzero


def rotations(n):
    return [tuple((x+j)%n for x in range(n)) for j in range(n)]


def words(A):
    d=len(A[0])
    S=[tuple(range(d))]
    seen=set(S)
    for f in S:
        for g in A:
            w=tuple(g[i] for i in f)
            if w not in seen:
                S.append(w)
                seen.add(w)
    return S


def mat(f):
    d=len(f)-1
    return Matrix(d,d,lambda i,j:int(f[i]==j)-int(f[-1]==j))


def independent(M):
    if not M:return []
    d=M[0].rows
    matrix=Matrix.hstack(*(m.reshape(d*d,1) for m in M))
    return [M[i] for i in matrix.rref()[1]]


def trace(A):
    mon=words(A)
    d=len(A[0])-1
    V=Matrix.hstack(*(mat(a).reshape(d*d,1) for a in mon))
    ix=V.rref()[1]
    basis=[mon[i] for i in ix]
    V=V[:,list(ix)]
    Vt=Matrix.hstack(*(mat(a).T.reshape(d*d,1) for a in basis))
    ker=(V.T*Vt).nullspace()
    J=[(V*v).reshape(d,d) for v in ker]
    Jp=J
    powers=[len(ix)]
    while Jp:
        powers.append(len(Jp))
        Jp=independent([j*k for j in Jp for k in J if not (j*k).is_zero_matrix])
    return basis,ker,powers,mon


def lists(h,basis,ker):
    G=rotations(h)
    V=[]
    for v in ker:
        den=lcm(*(a.q for a in v))
        W=[]
        for a,f in zip(v,basis):
            c=int(den*a)
            if c>=0:
                W.extend([f]*c)
            else:
                W.extend([tuple(g[i] for i in f) for g in G[1:]]*(-c))
        V.append(G+W)
    return V


def make(A,pad=0):
    h=len(A[0]);G=rotations(h)
    basis,ker,powers,mon=trace(A)
    rad=lists(h,basis,ker)
    m=max([2*h+1]+[len(L) for L in rad])+pad
    while gcd(h,m)>1:m+=1
    n=h*m
    key={(i%h,i%m):i for i in range(n)}
    assert len(key)==n
    T=[tuple((i+1)%n for i in range(n))]
    C=[(i,)*h for i in range(h)]
    # Shifts separate all output positions. Adjacent differences suffice on input.
    def add(L):
        F=L+[C[0]]*(m-len(L))
        assert G[0] in F and all(g in mon or g in C for g in F)
        assert len(F)==m
        T.append(tuple(key[F[i%m][i%h],0] for i in range(n)))
    for c in C:add([c]+G)
    for f in dict.fromkeys(A+basis):
        L=[tuple(g[i] for i in f) for g in G]
        add([C[0]]+L+G)
        add([L[0],C[0]]+L[1:]+G)
    for L in rad:add(L)
    assert any(len({g[i] for i in g})==1 for g in T)
    assert min(len(set(g)) for g in T)==h
    return h,m,powers,list(dict.fromkeys(T))


def projected(n,F,i):
    """Integer primitive-frequency projection via differences along prime lines.
    Multiplication by all 1-X^(n/p) annihilates every nonprimitive mode and
    no primitive mode. Conjugacy makes simultaneous vanishing equivalent to
    vanishing at one primitive root. All counts fit signed 64-bit integers.
    """
    import numpy as np
    assert 2**len(factors(n))*n < 2**62
    x=np.arange(n,dtype=np.int64)
    J=x[:,None]
    base=J*x%n
    live=np.zeros(n,dtype=bool)
    for g in F[1:]:
        ix=np.flatnonzero(~live)
        A=np.bincount((n*np.arange(len(ix),dtype=np.int64)[:,None]+
                      (i*np.array(g,dtype=np.int64)-base[ix])%n).ravel(),
                      minlength=len(ix)*n).reshape(len(ix),n)
        for p,_ in factors(n):
            A-=np.roll(A,n//p,axis=1)
        live[ix]=np.any(A,axis=1)
    return {int(j) for j in np.flatnonzero(live) if j>0}

def spectral(F):
    n=len(F[0])
    A={i:{i} for i in range(1,n)}
    H=[i for i in A if gcd(n,i)==1]
    for i in A:
        if n%i:continue
        keep=projected(n,F,i)
        if n<=60:
            assert keep=={j for j in A if any(nonzero(n,g,i,j) for g in F[1:])}
        for j in keep:
            for d in H:A[d*i%n].add(d*j%n)
    for k in A:
        for S in A.values():
            if k in S:S.update(A[k])
    J={(i,j) for i in A for j in A[i] if i not in A[j]}
    dims=[sum(map(len,A.values()))]
    B={i:{j for j in A[i] if i not in A[j]} for i in A}
    current=J
    while current:
        dims.append(len(current))
        current={(u,z) for u,v in current for z in B[v]}
    return dims


def audit(name,L,direct):
    h,m,p,F=make(L)
    n=h*m;b=m-1
    K=[k for k in range(2,n) if n%k==0 and all(
        g[(x+k)%n]%k==g[x]%k for x in range(n) for g in F)]
    assert K and all(max(K)%k==0 for k in K)
    # Saturation follows on every word from the identity slot of the first
    # nonpermutation and the tested smaller action on its whole target slice.
    s=max(K)//m
    assert max(K)==s*m and h%s==0
    for f in words(L):
        if all(f[(i+s)%h]==f[i] for i in range(h)):
            assert len(set(f))==1
    for f in F[1:]:
        assert len({x%m for x in f})==1
        assert any(all(f[x]%h==x%h for x in range(i,n,m)) for i in range(m))
    z=spectral(F)
    j=p[1] if len(p)>1 else 0
    dimJ=(m*m-m+1)*j+b*p[0]+b*m*(h-1)
    dimR=dimJ+h-1+b*b*(p[0]-j)+b
    assert [dimR,dimJ]==z[:2] and len(z)==2*len(p)+1,(name,h,m,p,z)
    print(name,'h,m,n,letters',h,m,n,len(F),'base powers',p,'new powers',z,flush=True)
    if direct:
        _,_,d,mon=trace(F)
        assert z==d
        for f in mon:
            if all(f[(x+max(K))%n]==f[x] for x in range(n)):
                assert len(set(f))==1
        print('direct trace and saturation for',len(mon),'words as transformations',d,flush=True)


if __name__=='__main__':
    small='direct' in sys.argv
    audit('prime2',[rotations(2)[1]],small)
    audit('prime3',[rotations(3)[1],(0,0,1)],False)
    audit('simple4',[rotations(4)[1],(0,0,1,1)],False)
    audit('quasi4',[rotations(4)[1],(0,2,0,0)],False)
    audit('quasi6',[rotations(6)[1],(0,0,0,2,2,2)],False)
