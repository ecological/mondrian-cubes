"""Independent product, matching and dissection check from the q_n_m lists. Python 3.10+."""
import csv
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import prod, factorial, gcd
from pathlib import Path
import sys
assert __debug__, 'Run with assertions enabled'

def axis_triples(S, target):
    """Generate unordered triples of axis spectra. Group by full integer product."""
    groups = defaultdict(list)
    for s in sorted(S):
        groups[prod(s)].append(s)
    for a, A in groups.items():
        if a**3 > target or target % a:
            continue
        ab = target // a
        for b, B in groups.items():
            if b < a or b*b > ab:
                continue
            c, rem = divmod(ab, b)
            if rem or c not in groups:
                continue
            for x,y,z in product(A, B, groups[c]):
                if a == b and x > y or b == c and y > z:
                    continue
                yield x,y,z

def solve_shapes(spectra, target):
    """A binary variable for every available ordered triple of the correct volume.
    Each axis-length requires a sum of these variables equal to its multiplicity.
    """
    X,Y,Z = spectra
    # Traverse lengths of X with the most common first. For distinct triples with
    # the same x, both the y and the z must be different.
    if X[0][1] > min(len(Y),len(Z)):
        return
    choices = []
    for x, demand in X:
        value, rem = divmod(target,x)
        if rem:
            return
        more = [(x,y,value//y) for y in Y if value % y == 0 and value//y in Z]
        if len(more) < demand:
            return
        choices.extend(more)
    need = {(0,x):k for x,k in X}
    need.update({(1,y):k for y,k in Y.items()})
    need.update({(2,z):k for z,k in Z.items()})
    inc = {key:0 for key in need}
    for i,shape in enumerate(choices):
        for key in enumerate(shape):
            inc[key] |= 1<<i
    def search(active,chosen):
        best = None
        for key,v in need.items():
            if v:
                mask = inc[key] & active
                slack = mask.bit_count()-v
                if slack < 0:
                    return
                if best is None or slack < best[0]:
                    best = slack, mask
        if best is None:
            yield tuple(sorted(chosen))
            return
        slack,mask = best
        # Either select a specific triple or omit it. If slack is zero it is forced.
        bit = mask & -mask
        shape = choices[bit.bit_length()-1]
        nxt = active ^ bit
        for key in enumerate(shape):
            need[key] -= 1
            if not need[key]:
                nxt &= ~inc[key]
        yield from search(nxt, chosen+[shape])
        for key in enumerate(shape):
            need[key] += 1
        if slack:
            yield from search(active^bit, chosen)
    yield from search((1<<len(choices))-1, [])

def match_all(n,P):
    L = factorial(n)
    V = L**3//n
    S = {(L,)*n}
    for m in range(1,(2*n-4)//3+1):
        with open(P / f'q_{n}_{m}') as rows:
            for line in rows:
                seq = tuple(sorted(map(int,line.split())))
                assert len(seq) == n and all(0 < v <= L for v in seq)
                S.add(seq)
    counts={s:Counter(s) for s in S}
    values={s:counts[s].most_common() for s in S}
    products=0
    found=set()
    for x,y,z in axis_triples(S,V**n):
        products+=1
        # The order agrees with the reference output convention for direct comparison.
        for result in solve_shapes((values[x],counts[y],counts[z]),V):
            assert len(set(result))==n
            assert tuple(tuple(sorted(c)) for c in zip(*result))==(x,y,z)
            assert all(prod(t)==V for t in result)
            found.add(result)
    return len(S), products, found

def compare_shapes(P,n,found):
    expected=set()
    for line in (P/f'boxes_{n}.txt').read_text().splitlines():
        nums=list(map(int,line.split()))
        assert len(nums)==3*n
        shape=tuple(sorted(tuple(nums[i:i+3]) for i in range(0,len(nums),3)))
        assert shape not in expected
        expected.add(shape)
    assert found==expected, (n,'Shape mismatch',found^expected)

def subset_totals(a):
    ans=[0]
    for x in a:
        ans.extend([v+x for v in ans])
    return ans

def section_options(L,T,d):
    # S is the set of boxes active between consecutive endpoints of axis d.
    u=(d+1)%3
    v=(d+2)%3
    weights=[t[u]*t[v] for t in T]
    options=[S for S,w in enumerate(subset_totals(weights)) if w==L*L]
    for k in (u,v):
        lines=[J for J,z in enumerate(subset_totals([t[k] for t in T])) if z==L]
        def ok(S):
            seen=0
            for J in lines:
                if not J & ~S:
                    seen |= J
                    if seen == S:
                        return True
            return False
        options=[S for S in options if ok(S)]
        if not options:
            return []
    return options

def assignments(L,T,d,options):
    # Enumerate all possible endpoint vectors along d by a sweep from 0 to L.
    n=len(T)
    start=[None]*n
    length=[t[d] for t in T]
    def walk(p,stay,unused):
        for S in options:
            if stay & ~S:
                continue
            entrants=S ^ stay
            if not entrants or entrants & ~unused:
                continue
            ends=[]
            for i in range(n):
                if entrants>>i & 1:
                    start[i]=p
                if S>>i & 1:
                    ends.append((start[i]+length[i],i))
            if any(b>L for b,i in ends):
                continue
            new=unused^entrants
            q=min(ends)[0]
            active=sum(1<<i for b,i in ends if b>q)
            if q==L:
                if new==0:
                    yield tuple(start)
            elif new:
                yield from walk(q,active,new)
    yield from walk(0,0,(1<<n)-1)

def normalized(T,U):
    # T are tile shape triples, U their origins, all in factorial grid units.
    L=factorial(len(T))
    out=[]
    for order in permutations(range(3)):
        for signs in product((0,1),repeat=3):
            B=[]
            for t,a in zip(T,U):
                pos=tuple(L-a[k]-t[k] if signs[k] else a[k] for k in order)
                B.append(pos+tuple(t[k] for k in order))
            out.append(tuple(sorted(B)))
    return min(out)

def layouts(L,T):
    n=len(T)
    pairs=list(combinations(range(n),2))
    options=[]
    for d in range(3):
        options.append(section_options(L,T,d))
        if not options[-1]:
            return
    lists={}
    for d in sorted(range(3),key=lambda j:len(options[j])):
        bymask=defaultdict(list)
        for A in assignments(L,T,d,options[d]):
            mask=0
            for bit,(i,j) in enumerate(pairs):
                if A[i]<A[j]+T[j][d] and A[j]<A[i]+T[i][d]:
                    mask|=1<<bit
            bymask[mask].append(A)
        if not bymask:
            return
        lists[d]=bymask
    for x,y,z in product(*[lists[k] for k in range(3)]):
        if x & y & z:
            continue
        for X,Y,Z in product(lists[0][x],lists[1][y],lists[2][z]):
            yield tuple(zip(X,Y,Z))

def run(P,n,found,compare):
    L=factorial(n)
    classes=set()
    raw=0
    for T in sorted(found):
        for coord in layouts(L,T):
            raw+=1
            classes.add(normalized(T,coord))
    sides = sorted(L//gcd(L,*(v for row in C for v in row)) for C in classes)
    if compare:
        compare_shapes(P,n,found)
        expected=set()
        for f in sorted(P.glob(f'class_{n}_*.csv')):
            with open(f) as rows:
                X=[tuple(map(int,row[1:])) for row in list(csv.reader(rows))[1:]]
            side=max(a[0]+a[3] for a in X)
            assert L%side==0
            v=tuple(sorted(tuple(a*(L//side) for a in row) for row in X))
            assert v not in expected
            expected.add(v)
        assert expected==classes, (n,'Canonical layout mismatch')
    return raw, sides

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path,help='directory containing q_n_m files')
    parser.add_argument('--through',type=int,default=15,choices=range(4,16))
    parser.add_argument('--lists-only',action='store_true',help='use q_n_m lists without comparing to the reference matching and packing outputs')
    args=parser.parse_args()
    print('n  spectra  products  shape_sets  packings  classes  primitive_cube_sides')
    for n in range(4,args.through+1):
        count,triples,found=match_all(n,args.directory)
        raw,sides=run(args.directory,n,found,not args.lists_only)
        print(n,count,triples,len(found),raw,len(sides),*sides,flush=True)
    if not args.lists_only:
        print('All candidate shape sets and canonical layouts match exactly.')
