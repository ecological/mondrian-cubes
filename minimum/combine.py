from collections import Counter,defaultdict
from itertools import combinations
from math import prod,factorial
from functools import lru_cache
import sys
def scale(n):
    return factorial(n)
def match(V,X,Y,Z):
    a,b,c=map(Counter,(X,Y,Z))
    # Each entry in O[x] is determined by y. Each shape may be used at most once.
    O={}
    for x in sorted(a,key=a.get,reverse=True):
        Vx,r=divmod(V,x)
        if r:return
        O[x]=[(y,Vx//y,(x,y,Vx//y))for y in b if Vx%y==0 and Vx//y in c]
        if len({s for y,z,s in O[x]})<a[x]:return
    def try_x(rem,used):
        if not rem:
            complete.add(tuple(sorted(used)))
            return
        choices={x:[(y,z,s)for y,z,s in O[x]if b[y] and c[z] and s not in used]for x in rem}
        x=min(rem,key=lambda k:len(choices[k])-a[k])
        for A in combinations(choices[x],a[x]):
            shapes={s for y,z,s in A}
            if len(shapes)!=a[x]:continue
            # At fixed x, distinct y give distinct z.
            for y,z,s in A:b[y]-=1;c[z]-=1
            try_x(rem-{x},used|shapes)
            for y,z,s in A:b[y]+=1;c[z]+=1
        return
    return try_x(set(a),set())

@lru_cache(maxsize=None)
def fingerprint(value):
    # An integer summary additive under multiplication, using 12 bits
    # per small prime. It only proposes candidates; products are checked in full.
    code=0
    for p in (2,3,5,7,11,13,17,19):
        code <<= 12
        while value%p==0:
            value//=p
            code+=1
    return code
complete=set()
def join(n):
    complete.clear()
    D=scale(n)
    assert D**3%n==0
    V=D**3//n
    spectra={(D,)*n:0}
    for m in range(1,(2*n-4)//3+1):
        with open(f'q_{n}_{m}')as rows:
            for row in rows:
                t=tuple(map(int,row.split()))
                assert len(t)==n and all(v>0 for v in t)
                spectra[t]=min(m,spectra.get(t,m))
    w=sorted((prod(x),x) for x in spectra)
    ix=defaultdict(list)
    key=[sum(map(fingerprint,x)) for _,x in w]
    for i,v in enumerate(key):ix[v].append(i)
    count=0
    expected=V**n
    targetkey=n*fingerprint(V)
    # Per spectrum, precompute a necessary test for one repeated length.
    # Equal x must use pairwise distinct y and z.
    filters=[]
    for a,x in w:
        u,mul=Counter(x).most_common(1)[0]
        filters.append((mul,u,set(x)))
    end=len(w)
    for i,(a,x) in enumerate(w):
        if a**3>expected:break
        L,r=divmod(expected,a)
        if r:continue
        while end>i and w[end-1][0]**2>L:end-=1
        rem=targetkey-key[i]
        for j in range(i,end):
            b,y=w[j]
            for k in ix.get(rem-key[j],()):
                if k<j or b*w[k][0]!=L:continue
                z=w[k][1]
                count+=1
                p,q,r=sorted((i,j,k),key=lambda index:filters[index][0],reverse=True)
                multiplicity,edge,_=filters[p]
                P,s=divmod(V,edge)
                if s:continue
                Y,Z=filters[q][2],filters[r][2]
                if len(Y)<multiplicity or len(Z)<multiplicity:continue
                if sum(1 for y0 in Y if P%y0==0 and P//y0 in Z)<multiplicity:continue
                match(V,x,y,z)
    print('n',n,'spectra',len(w),'products',count,flush=True)
    print('candidate shape sets', len(complete), flush=True)
    with open('boxes_'+str(n)+'.txt','w') as f:
        for q in sorted(complete):print(*[u for t in q for u in t],file=f)
if __name__=='__main__':
    assert __debug__
    for h in sys.argv[1:]:join(int(h))
