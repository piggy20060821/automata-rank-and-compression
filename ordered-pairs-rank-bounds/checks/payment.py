"""Rational certificate for the leading coefficient. No floating point decision."""
from fractions import Fraction as F
from math import comb
from itertools import product

class Polynomial:
    def __init__(self, a):
        self.a = tuple(map(F, a))
    def __getitem__(self, i):
        return self.a[i] if i<len(self.a) else F(0)
    def __add__(self, other):
        p=to_poly(other)
        return Polynomial(self[i]+p[i] for i in range(max(len(self.a),len(p.a))))
    __radd__=__add__
    def __neg__(self):
        return Polynomial(-x for x in self.a)
    def __sub__(self, other):
        return self+-to_poly(other)
    def __rsub__(self, other):
        return -self+other
    def __mul__(self, other):
        p=to_poly(other)
        return Polynomial(sum(self[j]*p[i-j] for j in range(i+1))
                           for i in range(len(self.a)+len(p.a)-1))
    __rmul__=__mul__
    def __truediv__(self, n):
        return self*F(1,n)
    def __pow__(self, n):
        return self*(self**(n-1)) if n else Polynomial([1])
    def __call__(self, x):
        return sum(a*x**i for i,a in enumerate(self.a))
    def interval(self, a,b):
        # p(a+(b-a)y) = sum c_j y^j = sum B_i binom(d,i)y^i(1-y)^(d-i).
        u=self(a+(b-a)*Polynomial([0,1]))
        d=len(u.a)-1
        return [sum(u[j]*comb(i,j)/comb(d,j) for j in range(i+1)) for i in range(d+1)]
def to_poly(y):
    return y if isinstance(y,Polynomial) else Polynomial([y])
x=Polynomial([0,1])
R=1-x
B=(1-(1-R/2)**3)/6 - R**3/700
cap=F(13,90)
smaller=F(13,90)-F(1,30000)
def check(p,lo,hi):
    # Try the unsplit interval, then bisect exactly if necessary.
    v=p.interval(lo,hi)
    if min(v)>0:
        return [(lo,hi,v)]
    mid=(lo+hi)/2
    assert min(p(lo),p(mid),p(hi))>0 and hi-lo>F(1,1000000)
    return check(p,lo,mid)+check(p,mid,hi)
def budgets():
    a=F(21,50)
    mid=x**3/2
    yield F(0),F(1,4),B+mid+(F(1,2)-x)*x**2-x**4/(2*a)
    yield F(1,4),F(3,10),B+mid+(F(1,2)-a)*x**2+a*(a-x)**2/2
    a=F(1,2)
    yield F(3,10),F(2,5),B+mid+(a-x)**2/4
    yield F(2,5),a,B+x**2*(2-x)/8+(a-x)**2/4
    yield a,F(1),B+x*R*(1+x)/8

def main():
    for u in F(9,2),F(10):
        print('saving line',F(1,8)-1/(4*u),F(1,4)-u/4-1/(4*u))
    assert F(5,72)+F(11,360)==F(1,10)
    assert F(67,72)+F(484,360)==F(91,40)
    integral=F(25,4*72*67)+F(11,4*360*44)
    assert integral==F(63,42880)>F(1,700)
    assert F(21,50)*(F(21,50)-F(1,4))>F(1,4)**2
    print('integral',integral,'target',cap,'test upper bound',smaller)
    for i,(lo,hi,p) in enumerate(budgets(),1):
        pieces=check(smaller-p,lo,hi)
        print('range',i,'coefficients of upper bound',*(str(a) for a in p.a))
        for l,h,v in pieces:
            print('  positive Bernstein gap over',l,h,*(str(t) for t in v))
    print('All inequalities passed over the full real interval [0,1].')
if __name__=='__main__':
    main()
