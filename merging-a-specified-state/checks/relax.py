"""Exact certificate against replacing the cover by a symmetric weight estimate."""
from fractions import Fraction as F
M=((2,3,0),(3,2,7),(0,7,1))
cap=(6,1,8)
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def fx(x):
    return [dot(row,x) for row in M]
def point(x):
    assert all(0<=a<=b for a,b in zip(x,cap))
    return sum(x),min(fx(x))
# Rows x(t), linearly interpolated, are feasible at every intermediate capacity t.
# Each row dot product is affine there, so the minimum lies above the chord.
data=[(0,0,0),(0,1,F(1,7)),(1,1,0),(2,1,0),cap]
points=list(map(point,data))
assert all(a<b for (a,_),(b,_) in zip(points,points[1:]))
area=sum((b-a)*(u+v) for (a,u),(b,v) in zip(points,points[1:]))
energy=dot(cap,fx(cap))
assert area-energy==F(2,7)
print('vertices of the lower polygon:',[(str(x),str(y)) for x,y in points])
print('twice area >=',area,'energy',energy,'difference',area-energy)
print('Strictly larger after dividing M by 7 and the masses by 15:',(area-energy)/(7*15**2))
