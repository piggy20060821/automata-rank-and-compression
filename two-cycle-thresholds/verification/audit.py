"""Independent exact finite checks, using the numbering q_1,...,q_(2m-1) of
Kisielewicz and Szykula, arXiv:1608.01268, Section 2. No Lean imports.
Python 3.10+. Run without -O. The searches do not use the lower bounds.
"""
from collections import deque

def check(m):
    n=2*m-1
    states=range(1,n+1)
    def a(i):
        return 1 if i==m else m+1 if i==n else i+1
    def b(i):
        if i<m: return i
        if i==m: return n
        if i==n: return m
        return i-m
    letters={'a':a,'b':b}
    def bit(i): return 1<<(i-1)
    full=(1<<n)-1
    top=(1<<m)-1
    low=full ^ top
    def images(f):
        v=[0]*n
        for i in states:v[f(i)-1] |= bit(i)
        def pre(s):
            t=0
            while s:
                head=s&-s
                t |= v[head.bit_length()-1]
                s ^= head
            return t
        return pre
    pre=[images(a),images(b)]
    def backwards(start,done):
        q=deque((s,0) for s in start)
        seen=set(start)
        while q:
            s,d=q.popleft()
            if done(s,d):return len(seen)
            for g in pre:
                t=g(s)
                if t not in seen:
                    q.append((t,d+1))
                    seen.add(t)
        raise AssertionError('target unreachable')
    got={}
    def record(s,d):
        t=(s&top).bit_count()
        r=(s&low).bit_count()
        for h in range(2,t+1):got.setdefault(('top',h),d)
        for h in range(2,r+1):got.setdefault(('bottom',h),d)
        if s==full:got['all']=d
        return s==full
    count=backwards([bit(i) for i in states],record)
    def extension(s,d):
        if s.bit_count()>=m:
            got['extend']=d
            return True
        return False
    ne=backwards([low],extension)
    def fibre(word,end):
        acc=0
        for i in states:
            j=i
            for c in word:j=letters[c](j)
            if bit(j)&end:acc |= bit(i)
        return acc
    def U(h):return ('b'+'a'*(2*m-1))*(h-2)+'b'+'a'*m+'b'
    for h in range(2,m+1):
        u=U(h)
        assert (fibre(u,1)&top).bit_count()==h
        assert got['top',h]==len(u)==2*m*h+2-3*m
        if h<m:
            assert (fibre('b'+u,1)&low).bit_count()==h
            assert got['bottom',h]==len(u)+1
    assert got['bottom',m-1]==2*m*m-5*m+3
    shortest='ba'+U(m)
    original='bab'+'a'*m+'b'+('a'*(m-1)+'b'+'a'*m+'b')*(m-2)
    assert fibre(shortest,1)==fibre(original,1)==full
    assert len(shortest)==got['all']==2*m*m-3*m+4
    assert len(original)==2*m*m-2*m+2==len(shortest)+m-2
    h=(m+1)//2
    w=('' if m%2 else 'b'+'a'*(h+1))+U(h)+'a'*(m-1)+'b'
    assert fibre(w,low).bit_count()==m
    assert got['extend']==len(w)==(m*m-m+2 if m%2 else m*m-3*m//2+4)
    if m<=8:
        assert got['extend']==[8,14,22,31,44,56][m-3]
    print(m,n,len(original),got['all'],got['bottom',m-1],got['extend'],count,ne,flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not disable assertions.')
    print('m n original_reset reset merge_short extend_short visited_fibres visited_extension')
    for m in range(3,13):check(m)
    print('All distances, row profiles and explicit words agree.')
