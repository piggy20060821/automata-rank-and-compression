"""Independent finite checks for the signed recovery construction. Python 3.10+."""
from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run without -O")

text = (Path(__file__).resolve().parents[1] / 'code/TreeGate.lean').read_text()
def table(name):
    block = text.split("def " + name + " :", 1)[1].split("\n\n", 1)[0]
    return [tuple(map(int, x.split(','))) for x in re.findall(r'!\[([0-9,]+)\]',block)]

f, = table('colour')
mark, = table('mark')
N = [tuple(range(16))] + table('perm')
assert len(f) == len(mark) == 16 and len(N) == 3
R = [tuple(p.index(x) for x in range(16)) for p in N]
assert R[1:] == table('rev')
assert N[1][N[2][0]] != N[2][N[1][0]]

def hit(t,x,y):
    return int((y+f[N[t][x]]-2*t)%3 == 0)

def entry(t,x,y):
    return hit(t,x,y) ^ int(t == 0)

def pattern(a,b,x,y):
    return tuple(entry(t, R[t][x] if a else x, (y+t*b)%3) for t in range(3))

def sign(z):
    return z[0]-z[1]-z[2]

for t,x in product(range(3), range(16)):
    assert (f[N[t][x]]-f[x]+t*mark[x])%3 == 0
    for k in range(5):
        z = x >> k
        assert len({R[t][w] >> k for w in range(16) if w >> k == z}) == 1

for a,b in product(range(2),repeat=2):
    values = Counter(sign(pattern(a,b,x,y)) for x,y in product(range(16),range(3)))
    assert values == ({0:48} if a or b else {0:21,1:18,-2:9})
print("192 gate inputs, both inverse tables and every prefix checked")

for u,v in product(range(1,7),range(1,5)):
    a,b = 2**u,3**v
    for r in range(a*b):
        pair = (1-comb(r,a-1)%2,1-comb(r,b-1)%3)
        assert pair == (int((r+1)%a != 0),int((r+1)%b != 0))
        assert (pair == (0,0)) == (r == a*b-1)
print("24 prime-power pairs, all intersection sizes checked")

def controls(r):
    return 1-comb(r,1)%2,1-comb(r,2)%3

example = [pattern(*controls(r),5,0) for r in (5,2,3,4)]
assert example == [(1,0,0),(1,0,1),(1,0,1),(1,1,0)]
print("Four-row example:",example)

# A nonconstant background at d = 25, h = 5. The columns are computed
# directly from the incidence tests, avoiding an enumeration of all masks.
rows = list(map(frozenset,combinations(range(25),5)))
j = rows[19321]
def background(row):
    return (8*int(1 in row) + 4*int({1,3} <= row) + 2*int({0,7,9} <= row)
            + int({2,4,7,8,11} <= row), (int({1,2} <= row)-int({0,7} <= row))%3)
x0,y0 = background(j)
freq = Counter()
for row in rows:
    x,y = background(row)
    z = pattern(*controls(len(row & j)),x ^ x0 ^ 5,(y-y0)%3)
    assert sign(z) == int(row == j)
    freq[z] += 1
print("One triple on all",len(rows),"rows:", sorted(freq.items()))

for m in range(1,8193):
    L = 4*(1 << (m-1).bit_length())
    assert 4*m <= L < 8*m
    assert 4*(m//5)*(L//m+1) <= L
print("Fixed-bit decoder count checked for 1 <= m <= 8192")
