"""Test every surviving ordered shape set by exact packing. Python 3.10+."""
from math import factorial,gcd,prod
from functools import lru_cache
import sys,csv
from itertools import permutations,product
def canonical(N,P):
    from math import lcm
    L=lcm(*N)
    def change(pi,r):
        q=[]
        for a,b in P:
            c=[(N[i]-b[i] if r[i] else a[i])*(L//N[i]) for i in pi]
            h=[(b[i]-a[i])*(L//N[i]) for i in pi]
            q.append(tuple(c+h))
        return tuple(sorted(q))
    return L,min(change(pi,r)for pi in permutations(range(3)) for r in product([0,1],repeat=3))
W=set()
seen=0
def pack(n,T):
    D=factorial(n)
    assert len(set(T))==len(T)==n and all(prod(t)*n==D**3 for t in T)
    H=[gcd(D,*(t[i] for t in T))for i in range(3)]
    N=tuple(D//h for h in H)
    T=[tuple(t[i]//H[i] for i in range(3)) for t in T]
    P=[]
    @lru_cache(None)
    def sums(rem,d):
        if not rem:return {0}
        a=sums(rem[1:],d)
        h=T[rem[0]][d]
        return a|{x+h for x in a if x+h<=N[d]}
    def place(rem):
        if not rem:
            global seen
            seen+=1
            W.add(canonical(N,P))
            return
        # Find the first uncovered cell in x, then y, then z order.
        for x in sorted({0}|{b[0] for a,b in P if b[0]<N[0]}):
            F=[(a,b)for a,b in P if a[0]<=x<b[0]]
            for y in sorted({0}|{b[1] for a,b in F if b[1]<N[1]}):
                z=0
                for l,h in sorted((a[2],b[2]) for a,b in F if a[1]<=y<b[1]):
                    if l!=z:break
                    z=h
                if z<N[2]:break
            if z<N[2]:break
        assert z<N[2]
        q=x,y,z
        for j in rem:
            p=tuple(q[i]+T[j][i]for i in range(3))
            if any(p[i]>N[i]for i in range(3)):continue
            if any(all(q[i]<b[i] and a[i]<p[i] for i in range(3)) for a,b in P):continue
            P.append((q,p))
            left=tuple(v for v in rem if v!=j)
            # Every remaining gap on each line is filled by a subset of unused lengths.
            ok=True
            for d in range(3):
                u,v=(d+1)%3,(d+2)%3
                S=sums(left,d)
                for r in [q[u],p[u]-1]:
                    for s in [q[v],p[v]-1]:
                        h=0
                        for l,t in sorted((a[d],b[d]) for a,b in P if a[u]<=r<b[u] and a[v]<=s<b[v]):
                            if l-h not in S:ok=False
                            h=t
                        if N[d]-h not in S:ok=False
                if not ok:break
            if ok:place(left)
            P.pop()
        return
    return place(tuple(range(n)))
if __name__=='__main__':
    assert __debug__
    for k in sys.argv[1:]:
        n=int(k)
        count=0
        W.clear();seen=0
        for line in open('boxes_'+k+'.txt'):
            vals=list(map(int,line.split()))
            assert len(vals)==3*n
            T=[tuple(vals[j:j+3])for j in range(0,3*n,3)]
            count+=1
            pack(n,T)
        print('n',n,'shape sets',count,'packings',seen,'classes',len(W),flush=True)

        for j,(L,A) in enumerate(sorted(W)):
            S=len(set(tuple(sorted(c[3:])) for c in A))
            print('n',n,'class',j+1,'side',L,'distinct shapes',S,'full spans',sum(L in t[3:] for t in A))
            with open(f'class_{n}_{j+1}.csv','w') as f:
                out=csv.writer(f)
                out.writerow('id x y z dx dy dz'.split())
                for i,b in enumerate(A):out.writerow([i+1]+list(b))
