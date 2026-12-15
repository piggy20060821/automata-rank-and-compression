"""Exact finite checks for the revision. Run with python3 and sympy.

The trace form is tr_V(XY) on a faithful characteristic-zero representation.
Its kernel is the Jacobson radical: in a composition series the trace is the
sum of the simple-character traces, with every simple constituent of the
algebra represented (faithfulness), each with a positive multiplicity.
The matrix trace pairing on each simple factor is nondegenerate.
"""
from collections import deque
from sympy import Matrix, zeros

def span(matrices, dimension):
    if not matrices:
        return []
    columns = Matrix.hstack(*(m.reshape(dimension**2, 1) for m in matrices))
    return [matrices[i] for i in columns.rref()[1]]

def product_span(left, right, dimension):
    products = [x*y for x in left for y in right]
    return span([m for m in products if m != zeros(dimension)], dimension)

def monoid(generators):
    unit = tuple(range(len(generators[0])))
    seen = {unit}
    todo = deque(seen)
    while todo:
        x = todo.popleft()
        for y in generators:
            xy = tuple(y[z] for z in x)
            if xy not in seen:
                seen.add(xy)
                todo.append(xy)
    return sorted(seen)

def on_augmentation(f):
    # Basis e_i-e_(n-1); each column is the image of one basis vector.
    d = len(f)-1
    return Matrix(d, d, lambda i,j: int(f[j]==i)-int(f[-1]==i))

def analyze(name, generators, expected, expected_nontrivial_blocks=None):
    mappings = monoid(generators)
    n = len(generators[0])
    d = n-1
    operators = [on_augmentation(f) for f in mappings]
    basis = span(operators, d)
    count = len(basis)
    flatten = Matrix.hstack(*(a.reshape(d*d,1) for a in basis))
    transpose = Matrix.hstack(*(a.T.reshape(d*d,1) for a in basis))
    trace_matrix = flatten.T*transpose
    kernel = trace_matrix.nullspace()
    radical = [(flatten*c).reshape(d,d) for c in kernel]
    radical2 = product_span(radical, radical, d)
    radical3 = product_span(radical2, radical, d)
    result = (count, len(radical), len(radical2), len(radical3))
    assert result == expected, (name, result, expected)
    assert len(generators) >= 2 and any(len(set(f))==1 for f in mappings)
    if expected_nontrivial_blocks is not None:
        # For a cycle on n states every congruence is reduction modulo k|n.
        candidates = []
        for k in range(2, n):
            if n % k:
                continue
            if all(f[j]%k == f[(j+k)%n]%k for f in generators for j in range(n)):
                candidates.append(k)
        assert candidates == expected_nontrivial_blocks
        if candidates:
            k = max(candidates)
            for f in mappings:
                constant_on_each = all(f[i] == f[(i+k)%n] for i in range(n))
                assert constant_on_each == (len(set(f))==1)
    print(name, "monoid",len(mappings), "dimensions (algebra, rad, rad^2, rad^3)", *result)

def cycle(n):
    return tuple((i+1)%n for i in range(n))

def single(n, e, v):
    return tuple(v if x == e else 0 for x in range(n))

if __name__ == '__main__':
    analyze("original six-state dihedral", [cycle(6), tuple(-i%6 for i in range(6)),(0,0,1,1,1,0)], (19,6,0,0), [])
    analyze("singleton cut n=4, h=2", [cycle(4),single(4,3,2)], (7,2,0,0), [2])
    analyze("singleton cut n=6, h=2", [cycle(6),single(6,4,3)], (17,6,0,0), [3])
    analyze("singleton cut n=9, h=3", [cycle(9),single(9,1,3)], (50,12,0,0), [3])
    analyze("nilpotence three, n=6", [cycle(6),(0,0,0,2,2,2)], (15,8,2,0), [2])
