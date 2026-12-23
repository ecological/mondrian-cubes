if not __debug__:raise SystemExit("Run without -O")
from itertools import combinations_with_replacement,permutations,combinations
from math import prod
from collections import Counter
S=[t for t in combinations_with_replacement(range(1,25),3) if prod(t)==720]
assert len(S)==16
C=Counter(a for t in S for a in set(t))
allcounts=Counter(a for t in S for a in t)
U=sorted(C)
def axes(D):
    L=[a for a in U if a<=D]
    limits=C.copy()
    pending=[0]*(D+1)
    count=Counter()
    res=set()
    calls=0
    def go(x,target,k,l):
        nonlocal calls
        calls+=1
        if target==0:
            y=next((v for v in range(x+1,D)if pending[v]),D)
            if y==D:
                if k==0:
                    res.add(tuple(count[a]for a in U))
            elif k:
                go(y,pending[y],k,0)
            return
        if k<=0:return
        for i in range(l,len(L)):
            a=L[i]
            v=720//a
            if x+a>D or v*k<target:break
            if v>target or count[a]==limits[a]:continue
            if v!=target and target-v<720//D:continue
            count[a]+=1
            pending[x+a]+=v
            go(x,target-v,k-1,i)
            pending[x+a]-=v
            count[a]-=1
    go(0,11520//D,16,0)
    print(D,len(res),calls,flush=True)
    return res
X=axes(24)
Z=axes(20)
T=tuple(allcounts[a] for a in U)
print(U,T)
pairs=[(x,y,z)for x in X for y in X if y>=x and (z:=tuple(v-p-q for v,p,q in zip(T,x,y)))in Z]
print('sum-compatible groups',len(pairs),flush=True)
O={t:[p for p in sorted(set(permutations(t))) if p[2]<=20]for t in S}
def combine(pairs):
    assigned=[]
    def go(rem):
        if not rem:
            yield tuple(sorted(assigned))
            return
        opts={t:[p for p in O[t]if all(C[i][p[i]]for i in range(3))]for t in rem}
        t=min(rem,key=lambda x:len(opts[x]))
        for p in opts[t]:
            assigned.append(p)
            for i in range(3):C[i][p[i]]-=1
            yield from go(rem-{t})
            for i in range(3):C[i][p[i]]+=1
            assigned.pop()
    for P in pairs:
        C=[dict(zip(U,t))for t in P]
        yield from go(set(S))
F=list(combine(pairs))
print('ordered shape sets',len(F),flush=True)
assert len(F)==1
N=(24,24,20)
T=F[0]
print("Only orientation left",T)
# A regular yz section through the (4,9,20) piece also meets every x-spanning piece.
fixed={p for p in T if p[0]==24 or p==(4,9,20)}
assert len(fixed)==4
available=set(T)-fixed
def fills(Q,p,d):
    # A line through the interior of this rectangle along d meets it and a subset of the rest.
    return any(sum(r[d] for r in R)+p[d]==N[d] for k in range(len(Q)) for R in combinations(Q-{p},k))
choices=0
for k in range(len(available)+1):
    for subset in combinations(available,k):
        Q=fixed|set(subset)
        if sum(p[1]*p[2] for p in Q)!=480:continue
        choices+=1
        assert any(not fills(Q,p,d) for p in Q for d in (1,2))
assert choices==6
print("Of six candidate sections of area 480, none passes all line sums.")
