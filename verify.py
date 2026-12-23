"""Verify the four uncut cubes and the 51-piece cube independently of the searches."""
import csv
from itertools import combinations,product
from math import prod,gcd
from pathlib import Path
root=Path(__file__).resolve().parent
def check(path,L,n,spans):
    rows=list(csv.reader((root/path).open()))[1:]
    assert list(range(1,n+1))==[int(t[0]) for t in rows]
    T=[tuple(map(int,t[1:]))for t in rows]
    assert gcd(L,*(v for t in T for v in t))==1
    assert all(len(t)==6 and all(t[i]>=0 and t[i+3]>0 and t[i]+t[i+3]<=L for i in range(3)) for t in T)
    assert all(n*prod(t[3:])==L**3 for t in T)
    assert len({tuple(sorted(t[3:])) for t in T})==n
    E=set()
    for i,j in combinations(range(n),2):
        a,b=T[i],T[j]
        overlaps=[min(a[d]+a[d+3],b[d]+b[d+3])-max(a[d],b[d])for d in range(3)]
        assert min(overlaps)<=0
        if min(overlaps)==0 and overlaps.count(0)==1:E.add((i+1,j+1))
    assert sum(L in t[3:]for t in T)==spans
    levels=[sorted({t[d]+v for t in T for v in (0,t[d+3])}) for d in range(3)]
    for i,S in enumerate(levels):
        assert all(any(t[i]<q<t[i]+t[i+3]for t in T) for q in S[1:-1])
    print(path,'volume',L**3//n,'shapes',n,'spans',spans,'cuts 0','contacts',len(E))
    if n>15:return
    # Every subcollection of size 2 through n-1. Equal volume to its bounding
    # box is equivalent to rectangular union because interiors are disjoint.
    for k in range(2,n):
        for A in combinations(T,k):
            volume=prod(max(t[j]+t[j+3]for t in A)-min(t[j]for t in A)for j in range(3))
            assert n*volume>k*L**3
    print('  proper subsets tested',2**n-n-2,'rectangular groups 0')
    if n!=14:return
    points=[]
    for p in product(*(s[1:-1] for s in levels)):
        m=sum(all(t[j]<=p[j]<=t[j]+t[j+3]for j in range(3))for t in T)
        if m>4:points.append((p,m))
    if L==2520:
        colors=[0,1,3,4,2,1,3,0,1,4,2,3,0,4]
        A,B=(4,6,7),(6,10,12)
    else:
        colors=[0,1,2,3,2,1,2,3,3,1,0,4,4,1]
        A,B=(2,3,8),(6,9,13)
    assert all(colors[i-1]!=colors[j-1]for i,j in E)
    assert (1,5) in E
    for pair,triangle in [((1,11),A),((11,5),B)]:
        for v in pair:
            assert set(combinations(sorted((*triangle,v)),2))<=E
    print('  minimum contact colors 5. High multiplicity points:',points)
    g=[gcd(L,*(t[j+3] for t in T)) for j in range(3)]
    base=tuple(L//a for a in g)
    assert base==((63,20,24) if L==2520 else (112,315,120))
    if L==2520:
        valid=[]
        for h in product(range(1,5),repeat=3):
            if prod(h)>4: continue
            shapes={tuple(sorted(t[i+3]//g[i]*h[i] for i in range(3))) for t in T}
            if len(shapes)==14:valid.append(h)
        assert valid==[(1,4,1),(2,1,2)]
        assert prod(base)*4==120960<112*315*120
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Please enable assertions.')
    for a,N,m in [('14_1',2520,4),('14_2',5040,2),('15_1',360,3),('15_2',540,3)]:
        check('reference/class_'+a+'.csv',N,int(a[:2]),m)
    check('reference/cube51.csv',514080,51,0)
    import fullcuts
    fullcuts.go()
