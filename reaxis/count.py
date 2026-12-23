"""Independent count of pre-reversal one-axis interval multigraphs for axes.cpp.
An active source group records its still open edges. A negative size
requires at least two distinct destinations, because the single incoming
edge there cannot meet two to four new boxes of equal axial length.
"""
from functools import cache
from itertools import product
from pathlib import Path
import re
import sys
from math import factorial
assert __debug__

@cache
def advance(unborn, levels, groups):
    active = sum(map(abs, groups))
    if levels==0:
        return int(unborn==0 and active>=2 and min(groups)>0)
    if unborn<levels or active+2*unborn < 3*levels+2:
        return 0
    total=0
    for finishes in product(*(range(abs(g)+int(g>0)) for g in groups)):
        ending=sum(finishes)
        if not 0<ending<active:
            continue
        one_source = max(finishes)==ending
        tail=tuple(g if a==0 else abs(g)-a for a,g in zip(finishes,groups) if abs(g)!=a)
        for birth in range(1,unborn+1):
            if birth==1 and (ending==1 or (one_source and ending<=4)):
                continue
            mark=-birth if ending==1 and birth<=4 else birth
            # Groups with equal sizes still represent distinct sources. The product
            # counts their choices separately. Sorting only merges equal suffix counts.
            total+=advance(unborn-birth,levels-1,tuple(sorted(tail+(mark,))))
    return total

def graphs(n,m):
    return sum(advance(n-k,m,(k,)) for k in range(2,n+1))

def allowed(n):
    # Expand the prime-power choices for divisors of D squared, retaining those through D.
    D=factorial(n)
    V=[1]
    u=D
    for p in range(2,n+1):
        e=0
        while u%p==0:
            u//=p
            e+=1
        if e:
            V=[a*p**k for a in V for k in range(2*e+1) if a*p**k<=D]
    return sorted(a for a in V if a*n>D)
if __name__=='__main__':
    data=Path(sys.argv[1]).read_text()
    rows={(int(n),int(m)):int(v) for n,m,v in re.findall(r'n=(\d+) m=(\d+) generated=(\d+)',data)}
    sizes={int(n):int(v) for n,v in re.findall(r'n=(\d+) scale=\d+ admissible lengths=(\d+)',data)}
    for n in range(4,16):
        g=[graphs(n,m) for m in range(1,(2*n-4)//3+1)]
        V=allowed(n)
        assert len(V)==sizes[n],n
        for m,count in enumerate(g,1):
            assert count==rows[n,m],(n,m,count,rows[n,m])
        print(n,len(V),sum(g),g,flush=True)
    print(advance.cache_info())
