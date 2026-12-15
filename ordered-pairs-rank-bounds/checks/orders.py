"""Exhaust every useful ordering and coloring by dynamic programming over edge sets."""
from itertools import combinations
from math import isqrt
from collections import Counter

def check(n):
    edges=list(combinations(range(n),2))
    N=len(edges)
    sets=[s for s in range(1<<n)]
    inS={s:sum(1<<i for i,(a,b) in enumerate(edges) if (s>>a)&(s>>b)&1) for s in sets}
    allv=(1<<n)-1
    mono={s:inS[s]|inS[s^allv] for s in sets}
    stars=[sum(1<<i for i,(a,b) in enumerate(edges) if a==x or b==x) for x in range(n)]
    choices=[[(mono[s],stars[a]&inS[s],stars[b]&inS[s]) for s in sets if inS[s]>>i&1]
             for i,(a,b) in enumerate(edges)]
    print('n',n,'edge subsets',1<<N)
    stats=Counter()
    # For fixed local allowance l, cost[G] is the smallest possible maximal
    # monochromatic count (including the current edge) over all orderings.
    for l in range(1,min(n,4)):
        cost=bytearray([N+1])*(1<<N)
        cost[0]=0
        maxlen={}
        for mask in range(1,1<<N):
            t=mask
            best=N+1
            while t:
                bit=t&-t
                i=bit.bit_length()-1
                t^=bit
                prev=cost[mask^bit]
                if prev>=best:
                    continue
                for inside,ax,by in choices[i]:
                    nxt=max(prev,(inside&mask).bit_count())
                    if nxt<best and (ax&mask).bit_count()<=l and (by&mask).bit_count()<=l:
                        best=nxt
                        if best==prev:
                            break
            cost[mask]=best
            if best>N:
                continue
            d=isqrt(best-1)+1
            M=mask.bit_count()
            assert M<=(d+l)*n
            stats['admissible sets']+=1
            stats['nontrivial comparisons']+=int((d+l)*n<N)
            maxlen[d]=max(maxlen.get(d,0),M)
        print('  allowance',l,'max edges by optimal integer d',sorted(maxlen.items()),flush=True)
    print('  totals',dict(stats))

def tight_splits():
    # A large instance for which complete enumeration is unnecessary.
    # Complete bipartite components of side d. To add xy in a component,
    # put only x,y from it on one side, and use the fixed bipartition on all
    # other components. This approaches the order of the abstract bound.
    for d in (2,5,11,25):
        k=5
        n=2*d*k
        E=[]
        peak=local=0
        for i in range(k):
            left=set(range(2*d*i,2*d*i+d))
            for a in range(d):
                for b in range(d):
                    x=2*d*i+a;y=2*d*i+d+b
                    S=({v for v in range(n) if v%(2*d)<d}-left)|{x,y}
                    E.append((x,y))
                    same=sum((u in S)==(v in S) for u,v in E)
                    ax=sum(u==x and v in S for u,v in E)
                    by=sum(v==y and u in S for u,v in E)
                    local=max(local,ax,by)
                    peak=max(peak,same)
                    assert same<=d*d and max(ax,by)<=1
        assert peak==(d-1)**2+1 and len(E)==d*n//2
        print('disjoint copies',n,'states',len(E),'marks','d',d,'max monochromatic',peak,'l',local)
if __name__=='__main__':
    for n in range(2,7):
        check(n)
    tight_splits()
