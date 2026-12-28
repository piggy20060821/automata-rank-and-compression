"""All arithmetic for the detectors and the BFS is integral."""
from itertools import permutations,product
from math import gcd
from collections import Counter
from random import Random

def basis(A):
    n=len(A[0])
    one=(1,)*n
    tagged=[(one,())]
    echelon={}
    rows=[]
    for vec,w in tagged:
        v=list(vec)
        for j in range(n):
            if not v[j]:
                continue
            if j in echelon:
                u=echelon[j]
                v=[u[j]*x-v[j]*y for x,y in zip(v,u)]
                g=gcd(*v)
                if g>1:
                    v=[x//g for x in v]
            else:
                echelon[j]=v
                rows.append((vec,w))
                for k,a in enumerate(A):
                    b=[0]*n
                    for i,t in enumerate(a):
                        b[t]+=vec[i]
                    tagged.append((tuple(b),w+(k,)))
                break
    assert len(rows)<=n
    for vec,w in rows:
        assert len(w)<n
        out=list(range(n))
        for k in w:
            out=[A[k][x] for x in out]
        assert tuple(out.count(i) for i in range(n))==vec
    return rows

def reach(S,moves):
    d={S:0}
    q=[S]
    for x in q:
        for a in moves:
            y=a[x]
            if y not in d:
                d[y]=1+d[x]
                q.append(y)
    return d

stats=Counter()
examples={}
def run(A,kind):
    n=len(A[0])
    Q=range(n)
    perm=[a for a in A if len(set(a))==n]
    if not all(len(reach(x,A))==n for x in Q):
        return
    st=len(reach(0,perm))==n
    full=2**n-1
    bits=[[i for i in Q if m>>i&1] for m in range(2**n)]
    forward=[[sum(1<<i for i in {a[x] for x in S}) for S in bits] for a in A]
    backward=[[sum(1<<i for i in Q if m>>a[i]&1) for m in range(2**n)] for a in A]
    im=reach(full,forward)
    r=min(x.bit_count() for x in im)
    rows=basis(A)
    stats['SC']+=1
    stats['ST']+=st
    stats['minimum between 1 and n']+=(1<r<n)
    stats['sync']+=r==1
    stats['rank of detector span full']+=len(rows)==n
    count=[[sum(v[i] for i in S) for S in bits] for v,w in rows]
    totals=list(map(sum,zip(*count)))
    for mask in range(1,full):
        Y=bits[mask]
        k=len(Y)
        if k*r<n:
            vals=[c[mask] for c in count]
            assert min(vals)<k or max(vals)>k
            stats['light tests']+=1
            stats['test needs positive change']+=min(vals)==k
        if k>n//2:
            continue
        d=reach(mask,backward)
        choices=[l for f,l in d.items() if totals[f]>=k*len(rows)]
        tag='ST' if st else 'nonST_sync' if r==1 else 'nonST_nonsync'
        key=tag+'_k'+str(k)
        if not choices:
            assert not st and r>1
            stats['permanent average loss']+=1
            examples.setdefault('never',(n,A,Y,rows))
            continue
        length=min(choices)
        if key not in examples or length*examples[key][1]>examples[key][0]*n:
            examples[key]=(length,n,A,Y,rows)
        if length>n:
            stats['over n']+=1
        if kind=='small' and st:
            assert min(l for f,l in reach(mask,[b for b,a in zip(backward,A) if a in perm]).items()
                       if totals[f]>=k*len(rows))>=length

if __name__=='__main__':
    for n in range(2,5):
        P=list(permutations(range(n)))
        T=list(product(range(n),repeat=n))
        for a in T:
            if any(tuple(p.index(a[x]) for x in p)<a for p in P):
                continue
            for b in T:
                run([a,b],'small')
    print('first-letter representatives n<=4',dict(sorted(stats.items())),flush=True)
    rng=Random(193)
    for n in range(5,10):
        for _ in range(45):
            a=list(range(n))
            b=list(range(n))
            rng.shuffle(a)
            rng.shuffle(b)
            c=tuple(rng.randrange(n) for _ in a)
            run([tuple(a),tuple(b),c],'random')
            run([tuple(a),c],'random')
        run([tuple((i+1)%n for i in range(n)),tuple(range(n-1))+(0,)],'critical')
        run([tuple(0 if i==1 else i for i in range(n))]+
            [tuple(j+1 if i==j else j if i==j+1 else i for i in range(n)) for j in range(n-1)],'path')
    print('all',dict(sorted(stats.items())),flush=True)
    for k,v in sorted(examples.items()):
        print(k,v)
