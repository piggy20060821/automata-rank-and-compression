"""Exact lower certificates and word extraction for fractional k-set coverage.

Usage: python3 rank_budget.py example.json   or   python3 rank_budget.py --test
Input has keys "letters" (list of transition maps on 0..n-1), "k" and
optionally "cover" (list of {"word": [letter indices], "weight": "1/3"}).
The lower bound assumes synchronization. A validated cover also witnesses it.
Only the optional cover check enumerates k-sets. Its cost can be exponential.
"""
import json
import sys
from collections import deque
from fractions import Fraction as F
from itertools import combinations
from math import comb

def bound(n, k, d):
    if not (2 <= k <= n and 1 <= d < n):
        raise ValueError('need 2 <= k <= n and 1 <= d < n')
    tau = (n-2)//d+1
    m = 1+(tau-1)*d
    L = F(tau)
    if k <= m:
        L = min(L, F((tau-1)*comb(n,k),comb(m,k)))
    return tau, m, L

def act(S, word, letters):
    for a in word:
        S = frozenset(letters[a][x] for x in S)
    return S

def verify(data):
    letters, k = data['letters'], data['k']
    if not letters or type(k) is not int:
        raise ValueError('expected a nonempty alphabet and an integer k')
    n = len(letters[0])
    Q = frozenset(range(n))
    if not all(len(f)==n and all(type(x) is int and x in Q for x in f) for f in letters):
        raise ValueError('not a complete transition table')
    d = n-min(map(lambda f:len(set(f)),letters))
    if not d:
        raise ValueError('only permutations, no reset for n >= 2')
    tau,m,L = bound(n,k,d)
    result = {'n':n,'k':k,'d':d,'reset_lower':tau,'fractional_lower_if_synchronizing':str(L)}
    if 'cover' not in data:
        return result
    weighted=[]
    for row in data['cover']:
        if type(row['weight']) not in (str,int):
            raise ValueError('use integers or exact fraction strings')
        p, word = F(row['weight']), row['word']
        if p<0 or not all(type(a) is int and 0<=a<len(letters) for a in word):
            raise ValueError('invalid weight or word')
        if p and word:
            weighted.append((p,word))
    B=sum((p*len(v) for p,v in weighted), F(0))
    for X in combinations(range(n),k):
        score=sum(p for p,v in weighted if len(act(X,v,letters))==1)
        if score<1:
            raise ValueError('missing coverage of '+str(X))
    if B<L:
        raise ArithmeticError('cost below certified minimum')
    S,reset=Q,[]
    while len(S)>1:
        s,j=len(S),min(k,len(S))
        candidates=[]
        for _,v in weighted:
            T=act(S,v,letters)
            t=len(T)
            if t<s and len(v)*comb(s,j)<=B*comb(s-t+1,j):
                candidates.append((t,len(v),v,T))
        if not candidates:
            raise ArithmeticError('no affordable step')
        _,_,v,S=min(candidates,key=lambda r:r[:2])
        reset.extend(v)
    if len(act(Q,reset,letters))!=1 or len(reset)<tau:
        raise ArithmeticError('incorrect reset witness')
    result.update(fractional_upper=str(B),optimal_cover=(B==L),reset_word=reset,
                  reset_upper=len(reset),optimal_word=(len(reset)==tau))
    return result

def family(n,d,k):
    """Every letter collapses one block onto its anchor, fixing the complement."""
    Q=frozenset(range(n))
    labels=[]; pos={}
    for S in combinations(range(n),d+1):
        for x in S:
            f=tuple(x if y in S else y for y in range(n))
            if f not in pos:
                pos[f]=len(labels);labels.append(f)
    def word(S):
        x,*rest=sorted(S)
        out=[]
        for i in range(0,len(rest),d):
            cells=set(rest[i:i+d])|{x}
            cells.update(sorted(Q-cells)[:d+1-len(cells)])
            out.append(pos[tuple(x if y in cells else y for y in range(n))])
        return out
    tau,m,L=bound(n,k,d)
    if L==tau:
        cover=[dict(word=word(Q),weight='1')]
    else:
        weight=str(F(1,comb(n-k,m-k)))
        cover=[dict(word=word(Y),weight=weight) for Y in combinations(range(n),m)]
    return dict(letters=labels,k=k,cover=cover)

def shortest(letters):
    start=frozenset(range(len(letters[0])))
    todo=deque([(start,0)]); seen={start}
    while todo:
        S,l=todo.popleft()
        if len(S)==1:
            return l
        for a in range(len(letters)):
            T=act(S,[a],letters)
            if T not in seen:
                seen.add(T);todo.append((T,l+1))
    raise ValueError('not synchronizing')

def tests():
    count=0; frac=0; families=0
    for n in range(2,10):
        for d in range(1,n):
            T=shortest(family(n,d,2)['letters'])
            families+=1
            for k in range(2,n+1):
                tau,m,L=bound(n,k,d)
                costs=[F(j*comb(n,k),comb(min(n,1+j*d),k))
                       for j in range(1,tau+1) if min(n,1+j*d)>=k]
                report=verify(family(n,d,k))
                if T!=tau or min(costs)!=L or not report['optimal_cover']:
                    raise ArithmeticError((n,k,d))
                count+=1
                frac+=int(L<T)
    bad=family(5,3,2);bad['cover'].pop()
    try:
        verify(bad)
    except ValueError as err:
        if 'missing coverage' not in str(err):
            raise
    else:
        raise ArithmeticError('an incomplete cover was accepted')
    print(f'{families} state-size/defect pairs, {count} exact covers, {frac} strictly below reset cost')
    print('All extracted words reset. All lower bounds and independently computed shortest lengths agree.')
    print('The incomplete cover is rejected.')

if __name__=='__main__':
    if sys.argv[1:]==['--test']:
        tests()
    elif len(sys.argv)==2:
        with open(sys.argv[1],encoding='utf-8') as f:
            print(json.dumps(verify(json.load(f)),indent=2))
    else:
        raise SystemExit(__doc__)
