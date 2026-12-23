"""Generate Table 1 from the exact coordinate files."""
from pathlib import Path
import csv
rows=[]
for j,s in enumerate([(40,126,105),(45,16,42)],1):
    with open('../reference/class_14_'+str(j)+'.csv') as f:
        raw=list(csv.reader(f))[1:]
    rows.append([])
    for t in raw:
        b=[int(k)for k in t[1:]]
        assert all(v%a==0 for v,a in zip(b,s*2))
        x,y,z,a,b,c=[v//u for v,u in zip(b,s*2)]
        rows[-1].append(rf'$({x},{y},{z})$ & ${a}\times {b}\times {c}$')
with open('table.tex','w') as f:
    print(r"\def\TableRows{%",file=f)
    for i,(p,q)in enumerate(zip(*rows),1):print(i,'&',p,'&',q,r'\\',file=f)
    print("}",file=f)
