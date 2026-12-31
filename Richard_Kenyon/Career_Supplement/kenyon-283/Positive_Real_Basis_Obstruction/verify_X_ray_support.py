#!/usr/bin/env python3
from itertools import product,combinations
C=range(3)
def W(c):
 return sum(all(x[j]!=c[2*j] and x[(j+1)%3]!=c[2*j+1] and
  {x[j],c[2*j]}=={x[(j+1)%3],c[2*j+1]} for j in range(3)) for x in product(C,repeat=3))
sup={}
for c in product(C,repeat=6):
 if W(c)>0:
  T=tuple(i for i in range(6) if (i%2==0 and c[i]==0) or (i%2==1 and c[i]!=0))
  assert len(T)==3
  sup.setdefault(T,c)
missing={(0,1,2),(2,3,4),(0,4,5)}
assert set(sup)==set(combinations(range(6),3))-missing
assert all(any(set(pair)<=set(T) for T in sup) for pair in combinations(range(6),2))
for T,c in sorted(sup.items()):print(''.join(map(str,T)),''.join(map(str,c)))
print('all 729 words verified; exactly 17 triples; every pair feasible')
