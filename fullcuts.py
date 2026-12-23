"""All full-cut layouts at 15, reduced to the two minimum layouts."""
import csv,sys
from fractions import Fraction as F
from itertools import combinations
from math import lcm,prod,gcd
from pathlib import Path
root=Path(__file__).resolve().parent/'reference'
assert __debug__
def read(s):
    with (root/(s+'.csv')).open() as f:
        return [tuple(map(int,t[1:]))for t in list(csv.reader(f))[1:]]
def go(write=False):
    sides=[360,540]
    for j,D in enumerate((2520,5040),1):
        B=read(f'class_14_{j}')
        for i in range(3):
            W=[tuple(F(x,D)*(F(14,15)if k%3==i else 1)for k,x in enumerate(v))for v in B]
            W.append(tuple([F(14,15)if k==i else 0 for k in range(3)]+[F(1,15)if k==i else 1 for k in range(3)]))
            L=lcm(*(x.denominator for v in W for x in v))
            T=[tuple(int(x*L)for x in v)for v in W]
            assert len(T)==15 and gcd(L,*(x for v in T for x in v))==1
            assert all(prod(v[3:])*15==L**3 and all(0<=v[d]<v[d]+v[d+3]<=L for d in range(3)) for v in T)
            assert len({tuple(sorted(v[3:]))for v in T})==15
            assert all(any(v[d]+v[d+3]<=w[d] or w[d]+w[d+3]<=v[d]for d in range(3))for v,w in combinations(T,2))
            assert [(d,x)for d in range(3)for x in {v[d]for v in T}-{0}
                    if not any(v[d]<x<v[d]+v[d+3]for v in T)]==[(i,L*14//15)]
            name='cut_'+str(j)+'_'+'xyz'[i]
            if write:
                with (root/(name+'.csv')).open('w',newline='')as f:
                    out=csv.writer(f)
                    out.writerow('id x y z dx dy dz'.split())
                    for k,t in enumerate(T,1):out.writerow([k,*t])
            assert read(name)==T
            print(name,'side',L,'15 distinct shapes, one full cut')
            sides.append(L)
    assert sides==[360,540,1080,12600,1260,2520,75600,25200] and len(set(sides))==8
    assert sorted(x for x in sides if not any(x%y==0 and y<x for y in sides))==[360,540,1260]
if __name__=='__main__':go('--write' in sys.argv)
