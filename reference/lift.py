"""Build the 51-box no-span example from a smaller integer cube."""
from fractions import Fraction as F
from math import lcm,prod
from itertools import combinations
from pathlib import Path
import csv

HERE=Path(__file__).resolve().parent

def seed():
    with open(HERE/'cube140.csv') as f:
        R=list(csv.reader(f))[1:]
    K=2520
    return [tuple(F(int(u),K) for u in t[1:]) for t in R]

m=17
x,y,z,a=F(2,m+3),F(m-1,2*m),F(m+3,3*(m-1)),F(m+3,3*(m+1))
u,v=F(0),F(1)
minor=[(u,u,u,x,y,z),(u,y,u,x,v-y,a),(x,u,a,v-x,y,z-a)]
major=[(x,u,u,v-x,v,a),(u,y,a,v,v-y,v-a),(u,u,z,v,y,v-z)]
def refine(box,axes,perm):
    p=list(box[:3]);s=list(box[3:])
    t=len(axes)+14
    for d in axes:
        h=s.copy();h[d]/=t
        yield tuple(p+h)
        p[d]+=h[d];s[d]-=h[d];t-=1
    for tile in seed():
        q=tuple(p[j]+tile[k]*s[j] for j,k in enumerate(perm))
        w=tuple(tile[k+3]*s[j] for j,k in enumerate(perm))
        yield q+w

def shapes(T):
    return {tuple(sorted(t[3:]))for t in T}

def scale(T):
    return lcm(*(q.denominator for t in T for q in t))

def new51():
    modes=[((1,0,1), (0,2,1)), ((0,1,0), (2,0,1)), ((), (0,1,2))]
    return minor+[t for b,h in zip(major,modes) for t in refine(b,*h)]

def check(T):
    n=len(T)
    N=scale(T)
    Q=[tuple(int(q*N) for q in t) for t in T]
    assert all(all(0<t[i+3]<N and 0<=t[i]<=N-t[i+3] for i in range(3)) for t in Q)
    assert all(prod(t[3:])*n==N**3 for t in Q)
    assert len(shapes(Q))==n
    assert all(any(u[i]+u[i+3]<=v[i] or v[i]+v[i+3]<=u[i] for i in range(3))
               for u,v in combinations(Q,2))
    assert all(any(t[i]<e<t[i]+t[i+3] for t in Q)for i in range(3)
               for e in {v[i] for v in Q}-{0})
    print('pieces',n,'side',N,'common volume',N**3//n,'pairs',n*(n-1)//2)
    path=HERE/f'cube{n}.csv'
    rows=[('id','x','y','z','dx','dy','dz')]+[(j,*t) for j,t in enumerate(Q,1)]
    if path.exists():
        with path.open(newline='') as f: assert list(csv.reader(f))==[list(map(str,r))for r in rows]
    else:
        with path.open('w',newline='') as f:csv.writer(f).writerows(rows)
    return N,Q

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    check(new51())
