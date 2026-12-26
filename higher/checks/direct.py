"""Second integer check of all 19 finite cases, using explicit bounding boxes.

Uses the same generator as verify.py. The geometry and closure checks
are independent of the bit representation. Run without -O.
"""
from itertools import combinations
from math import prod
from constructions import seven

if not __debug__:
    raise RuntimeError("please enable assertions")

def disjoint(a,b):
    for (lo,hi),(x,y) in zip(a,b):
        if lo>=y or x>=hi:
            return True
    return False

def hull(a,b):
    return tuple((min(x,u),max(y,v)) for (x,y),(u,v) in zip(a,b))

def audits(d):
    L, boxes=seven(d)
    n=len(boxes)
    target=((0,L),)*d
    assert type(L) is int and L > 0 and n == 60
    assert all(len(b)==d and all(type(x) is type(y) is int and 0<=x<y<=L for x,y in b) for b in boxes)
    assert all(any(b[j]!=(0,L) for b in boxes) for j in range(d))
    assert all(n*prod(y-x for x,y in b)==L**d for b in boxes)
    assert len(set(tuple(sorted(y-x for x,y in b)) for b in boxes))==n
    memo={target}
    for a,b in combinations(boxes,2):
        assert disjoint(a,b)
        x=hull(a,b)
        todo=[]
        while x not in memo:
            todo.append(x)
            for z in boxes:
                if not disjoint(x,z):
                    h=hull(x,z)
                    if h!=x:
                        x=h
                        break
            else: raise ValueError((d,x,a,b))
        memo.update(todo)
    print("direct",d,n,len(memo),L,flush=True)

for d in range(5,24):audits(d)
