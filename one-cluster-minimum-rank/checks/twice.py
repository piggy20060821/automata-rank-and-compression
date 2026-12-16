"""Sharpness experiment for a cycle on r pairs with one further letter."""
from itertools import permutations
from collections import deque

def path(b):
    size = len(b)
    mask = (1<<size)-1
    seen = {mask}
    queue = deque([(mask,"")])
    while queue:
        s,w = queue.popleft()
        if not s:
            return w
        rot = ((s<<1)&mask)|(s>>(size-1))
        t = s&~1
        new = 0
        while t:
            y=t&-t
            new |= 1<<b[y.bit_length()-1]
            t ^= y
        for a,u in (("a",rot),("b",new)):
            if u not in seen:
                queue.append((u,w+a))
                seen.add(u)
    assert False

if __name__ == "__main__":
    for r in range(1,9):
        best=-1
        number=0
        for b in permutations(range(r)):
            w=path(b)
            if len(w)>best:
                best,s,t,number=len(w),b,w,1
            elif len(w)==best:
                number+=1
        print(r,best,r*(r+1)//2,number,s,t,flush=True)
