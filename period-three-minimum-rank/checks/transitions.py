"""Finite independent checks from physical transition tables. Run with Python >= 3.10."""
from collections import deque
from math import gcd

def table(r,m,h=None,ternary=False):
    if h is None: h=r
    assert r>=h>=2 and m>=2
    phases = [(i,x,ok) for i in range(r) for x in range(m)
              for ok in ((0,1) if 0<i<h else (0,))]
    encode = {t:i for i,t in enumerate(phases)}
    def edge(source,c):
        i,x,flag=source
        ok=0
        if i==0:
            ok=int(c==(2 if ternary else 1))
        elif i<h-1:
            ok=int(flag and c==0)
        elif i==h-1 and flag:
            if c==0: x=(x+1)%m
            if c==1 and x==m-1: x=0
        return encode[(i+1)%r,x,ok]
    actions = [[edge(s,c) for s in phases] for c in range(3 if ternary else 2)]
    assert len(phases)==(r+h-1)*m
    return phases,actions

def period(actions):
    n=len(actions[0]); seen={0:0}; q=deque([0])
    rev=[[] for _ in range(n)]
    while q:
        x=q.popleft()
        for act in actions:
            y=act[x]
            rev[y].append(x)
            if y not in seen:
                seen[y]=seen[x]+1
                q.append(y)
    assert len(seen)==n
    visited={0}; q.append(0)
    while q:
        for y in rev[q.popleft()]:
            if y not in visited:
                visited.add(y); q.append(y)
    assert len(visited)==n
    return gcd(*(seen[x]+1-seen[a[x]] for x in seen for a in actions))

def solve(actions,target):
    start=(1<<len(actions[0]))-1
    nxt=[[1<<y for y in row] for row in actions]
    seen={start}; q=deque([(start,0)])
    while q:
        S,L=q.popleft()
        if S.bit_count()==target: return L,len(seen)
        assert S.bit_count()>target
        for a in nxt:
            T=0; t=S
            while t:
                b=t&-t
                T|=a[b.bit_length()-1]; t-=b
            if T not in seen:
                seen.add(T); q.append((T,L+1))
    raise AssertionError('target not reached')

def specimen(r,m,ternary):
    a=[2 if ternary else 1]+[0]*(r-1); b=a[:-1]+[1]
    if ternary:
        return ((b+(a*(m-1)+b)*(m-2)+[0])*r)[:-1]
    one=b[:-1]
    return one*r+(a*(m-1)+one)*(r*(m-2))+[1]

def marker_word(r,m,h):
    a=[2]+[0]*(h-1); b=a[:-1]+[1]
    g=gcd(r,h); q=r//g
    one=b*q+(a*((m-1)*q)+b*q)*(m-2)
    return ((one+[0])*g)[:-1]

def run(actions,w):
    S=set(range(len(actions[0])))
    for c in w: S={actions[c][x] for x in S}
    return len(S)

def main():
    cases=0
    for r in range(2,8):
        for m in range(2,8):
            for three in (False,True):
                if r*m>17: continue
                _,tab=table(r,m,r,three)
                assert period(tab)==r
                t=r*r*(m-1)**2+(r-1 if three else 1-r*(m-1))
                w=specimen(r,m,three)
                assert len(w)==t and run(tab,w)==r, (r,m,three)
                value,count=solve(tab,r)
                print('r m letters n length visited',r,m,len(tab),len(tab[0]),value,count,flush=True)
                assert value==t,(r,m,three,t,value)
                cases+=1
    print('exact full code BFS cases',cases)
    for r in [3,4,7,11,19]:
        for m in [2,3,8,17,50]:
            for three in (False,True):
                _,tab=table(r,m,r,three)
                assert period(tab)==r
                w=specimen(r,m,three)
                assert len(w)==r*r*(m-1)**2+(r-1 if three else 1-r*(m-1))
                assert run(tab,w)==r
    print('longer witness and connectivity tests',50)
    total=0
    for r in range(3,8):
        for h in range(2,r):
            for m in range(2,7):
                if r*m>16: continue
                _,tab=table(r,m,h,True)
                w=marker_word(r,m,h)
                t=r*h*(m-1)**2+gcd(r,h)-1
                value,count=solve(tab,r)
                print('r m h n length visited',r,m,h,len(tab[0]),value,count)
                assert period(tab)==r and run(tab,w)==r and len(w)==value==t
                total+=1
    print('shorter marker code BFS cases',total)
if __name__=='__main__':main()
