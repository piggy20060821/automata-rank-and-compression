"""Independent exact checks of both two-block constructions (Python + sympy).
Place round17_radical_check.py in this directory to reuse rational arithmetic.
"""
from collections import deque
from round17_radical_check import analyze, monoid, single, cycle


def make(r, s, ternary):
    n = r+s
    if ternary:
        turn = tuple((i+1)%r for i in range(r))+tuple(r+(i+1)%s for i in range(s))
        forward = tuple(r+int(i==0) for i in range(n))
        backward = tuple(int(i==r+s-1) for i in range(n))
        return [turn, forward, backward]
    alpha = tuple((i+1)%r for i in range(r))+tuple(int(j==s-1) for j in range(s))
    beta = tuple(r+int(i==0) for i in range(r))+tuple(r+(j+1)%s for j in range(s))
    return [alpha, beta]


def partitions(n):
    def extend(prefix, maximum):
        if len(prefix)==n:
            yield prefix
            return
        for label in range(maximum+2):
            yield from extend(prefix+(label,), max(label,maximum))
    return extend((0,),0)


def refines(left,right):
    return all(left[x]!=left[y] or right[x]==right[y]
               for x in range(len(left)) for y in range(x))


def check_combinatorics(gens, designated, reset_length):
    n = len(designated)
    nontrivial = [p for p in partitions(n) if len(set(p))<n
                  and all(refines(p,tuple(p[f[x]] for x in range(n))) for f in gens)]
    assert designated in nontrivial
    assert all(refines(designated,p) for p in nontrivial)
    m = monoid(gens)
    assert all(refines(designated,f) == (len(set(f))==1) for f in m)
    for x in range(n):
        assert len({f[x] for f in m})==n
    start = tuple(range(n))
    seen = {start}
    queue = deque([(start,0)])
    while queue:
        image, length = queue.popleft()
        if len(image)==1:
            assert length == reset_length
            return
        for f in gens:
            new = tuple(sorted({f[x] for x in image}))
            if new not in seen:
                seen.add(new)
                queue.append((new,length+1))
    raise AssertionError("not synchronizing")


if __name__ == '__main__':
    for r,s in ((2,3),(2,4),(3,3),(3,4),(2,5),(2,6),(3,5),(4,4)):
        n = r+s
        designated = (0,)*r+(1,)*s
        for ternary in (False, True):
            g = make(r,s,ternary)
            check_combinatorics(g, designated, 2 if ternary else 3)
            radical = n-2 if ternary else 0
            analyze(f'{"ternary" if ternary else "binary"} {r}+{s}',g,
                    ((n-2)**2+1+radical,radical,0,0))
    # At the same degree, six, all three behaviours have binary witnesses.
    check_combinatorics([cycle(6),single(6,4,3)], (0,1,2,0,1,2), 2)
    analyze('binary cyclic 6 square zero', [cycle(6),single(6,4,3)], (17,6,0,0))
    g = [cycle(6), (0,0,0,2,2,2)]
    check_combinatorics(g, (0,1,0,1,0,1), 2)
    analyze('binary cyclic 6 index three',g,(15,8,2,0))
