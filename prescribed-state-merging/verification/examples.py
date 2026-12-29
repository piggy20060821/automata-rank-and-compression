"""Check ten base examples from Douglas and Mghirbi, Theorem B.
See https://doi.org/10.5281/zenodo.25461657 (version 1.0.0, Section 4.1).
The test constructs transitions locally. Supply the paper as an optional
argument to verify the edition by its SHA-256 checksum.
"""
import sys
"""Independent implementation from Douglas & Mghirbi, Theorem B / page 10.
Only base sizes n_d, no interpolation. Graph iteration at integer distances."""
from collections import deque
import hashlib
from pathlib import Path
if len(sys.argv)>1:
 assert hashlib.sha256(Path(sys.argv[1]).read_bytes()).hexdigest()=='bb0123972f82703971b80b4da8315df1627cbed101390584a4b6a4d9b7611415'
def check(d):
 R=3*d; L=d+1; m=R*L
 P=0; A=1; S=A+m-R; E=S+m; I=E+m; n=I+m
 assert n==4*m-R+1
 a=[None]*n;b=[None]*n
 def jump(x):return x+(m-x)//L
 a[P]=P;b[P]=I
 for x in range(m):
  a[A+x]=A+(x+1)%m
  b[A+x]=S+jump(x)
  if x>=R:
   a[S+x]=S+x+1 if x<m-1 else A
   b[S+x]=S+x if x<m-1 else E
  a[E+x]=E+x+1 if x<m-1 else I+d
  b[E+x]=E if x==0 else S+jump(x-1)
  a[I+x]=I+x+1 if x<m-1 else A+d
  b[I+x]=P
 assert all(0<=u<n for u in a+b)
 adj=[(a[i],b[i]) for i in range(n)]
 rev=[[] for _ in adj]
 for i,js in enumerate(adj):
  for j in js:rev[j].append(i)
 for graph in (adj,rev):
  q=deque([P]);seen={P}
  while q:
   for y in graph[q.popleft()]:
    if y not in seen:q.append(y);seen.add(y)
  assert len(seen)==n
 def tick(states,steps):
  for j in range(steps):states={a[i] for i in states}
  return states
 def step(states):return {b[i] for i in states}
 w=tick(step(tick(set(range(n)),2*m)),m);l=3*m+1
 while len(w)>1:
  assert min(w)>=A and max(w)<A+m
  t=(A-min(w))%m
  last=max(w)-min(w)
  w=tick(step(tick(w,t)),m)
  assert max(w)-min(w)<last
  l+=t+1+m
 assert len(w)==1 and l<=(n-1)**2
 def shortest():
  q=deque(range(1,n))
  seen=bytearray(n*n);seen[1:n]=b'\1'*(n-1)
  k=0;tested=0
  while q:
   k+=1
   for _ in range(len(q)):
    x,y=divmod(q.popleft(),n);tested+=1
    for t in (a,b):
     i,j=t[x],t[y]
     if i==j:return k,tested
     index=i*n+j if i<j else j*n+i
     if not seen[index]:
      seen[index]=1;q.append(index)
  raise ValueError('no collision')
 shortest_length,pairs=shortest()
 expected=(d+1)*m-d*R+d+3
 assert shortest_length==expected
 print(d,n,shortest_length,expected,pairs,l,sep=',',flush=True)
if __name__=='__main__':
 print('d,n,first_merge,formula,pairs_expanded,reset_witness_length')
 for d in range(3,13): check(d)
