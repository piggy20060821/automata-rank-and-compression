"""Nested graphs only.  Tests the stronger input conditions, not physical realizability."""
from math import isqrt
def test(m, g, fill=False):
    assert m>=3 and g>=1
    extras=2*(m-2) if fill else 0
    blocks=[]
    r=0
    for i in range(g+extras):
        s=m+int(i>=g)
        L=list(range(r,r+s))
        R=list(range(r+s,r+s+m))
        blocks.append((L,R))
        r+=m+s
    Y=(1<<r)-1
    def mask(a): return sum(1<<v for v in a)
    whole=mask(x for L,R in blocks for x in L)
    b=whole.bit_count()-(m-1)
    # One left vertex is retained instead of m, and one right vertex is added.
    b+=1
    z=max(0,r-2*b)
    assert z==(0 if fill else 2*m-4)
    assert (2*b==r) == fill
    N=[0]*r
    marked=set()
    def insert(x,y):
        assert x!=y and not ((N[x]>>y)&1)
        N[x]|=1<<y
        N[y]|=1<<x
    count=0
    slack=0
    for t in range(m):
        for i,(L,R) in enumerate(blocks):
            for j,y in enumerate(R):
                x=L[(t+j)%len(L)]
                if i<g:
                    S=(whole ^ mask(L)) | (1<<x) | (1<<y)
                    assert S.bit_count()==b and (x,y) not in marked
                    assert not ((N[x]>>y)&1)
                    K=1+max(row.bit_count() for row in N)
                    W=Y^S
                    mono=r
                    for v,row in enumerate(N):
                        if (S>>v)&1:
                            assert row&S==0
                            assert (row&W).bit_count()>=K-3
                        else:
                            mono+=(row&W).bit_count()
                        assert K-3<=row.bit_count()<=K-1
                    assert mono<=z*K+3*r
                    slack=max(slack,mono-z*K)
                    marked.add((x,y))
                    count+=1
                insert(x,y)
    assert count==g*m*m
    assert all((N[x]>>y)&1 for x,y in marked)
    h=max(z,isqrt(2*r-1)+1,3)
    assert count<=3145984*r*h
    if fill:
        assert r<=6*m*m and count==m**3
        assert 216*count**2>=r**3
    else:
        assert 4*count>=r*z
    return (m,g,extras,r,b,z,count,h,slack)
if __name__=='__main__':
    print("m g extra r b z M h max_excess")
    for m in (3,4,5,7,11,15,21):
        print(*test(m,max(1,isqrt(m))))
        print(*test(m,m,True))
