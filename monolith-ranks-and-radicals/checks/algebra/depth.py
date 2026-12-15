"""Check the equality construction by exact transition images and signed rows."""
from itertools import product
from collections import defaultdict

def states(r,k):
    if k==0:return [(t,) for t in range(r)]
    return [x+(t,) for x in states(r,k-1) for t in (0,1)]+[(0,)*k+(t,) for t in range(2,r)]

def test(r,k):
    X=states(r,k)
    Q=set(X)
    n=len(Q)
    assert n==len(X)==1+(2**(k+1)-1)*(r-1)
    lines=[]
    for i in range(k+1):
        for tail in product(range(2),repeat=k-i):
            lines.append(tuple((0,)*i+(t,)+tail for t in range(r)))
    cover=set(lines[0])
    todo=list(lines[1:])
    while todo:
        line=next(L for L in todo if not cover.isdisjoint(L))
        cover.update(line)
        todo.remove(line)
    assert cover==Q
    line_sets={frozenset(L) for L in lines}
    assert all({x[j] for x in Q}==set(range(r)) for j in range(k+1))
    # Every reading letter sees either one value or the full alphabet on a line.
    assert all(len({x[j] for x in L}) in [1,r] for L in lines for j in range(k+1))
    def write(x,j,t):return x[:j]+(t,)+(0,)*(k-j)
    alt={X[0]:1,(1,)+(0,)*k:-1}
    for j in range(1,k+1):
        for t in range(2):
            U={write(x,j,t) for x in X}
            assert U<=Q and len(U)==1+(2**j-1)*(r-1)
            for L in lines:
                out=frozenset(write(x,j,t) for x in L)
                assert len(out)==1 or out in line_sets
        # On every single-coordinate test, the two restrictions agree or both reset.
        for z in range(k+1):
            pair={(write(x,j,0)[z],write(x,j,1)[z]) for x in X}
            assert len(pair)==1 or all(a==b for a,b in pair)
        U=defaultdict(int)
        for x,a in alt.items():
            U[write(x,j,0)]+=a
            U[write(x,j,1)]-=a
        alt={x:a for x,a in U.items() if a}
        assert len(alt)==2**(j+1) and set(alt.values())=={-1,1}
    assert all(x in Q for x in alt)
    return n,len(lines),len(alt)

if __name__=='__main__':
    for r in [2,3,4,5,7,10]:
        print('r',r,'(states,lines,support) for k=1,...,7',[test(r,k) for k in range(1,8)])
    print('All 42 parameter choices verified.')

