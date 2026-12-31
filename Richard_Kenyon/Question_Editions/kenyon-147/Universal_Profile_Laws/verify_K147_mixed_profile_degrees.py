#!/usr/bin/env python3
from fractions import Fraction
from itertools import product
import random
rng=random.Random(14720261231)
N=800
# q=3 profiles (all strict interior, mass 2), common even degree scale.
targets=((Fraction(2,3),)*3,(Fraction(4,5),Fraction(7,10),Fraction(1,2)),(Fraction(9,10),Fraction(3,5),Fraction(1,2)))

def coeffs(vals,total):
    def rec(i,r,ms):
        if i==len(vals):
            if r==0: yield tuple(ms)
            return
        for t in range(r//vals[i]+1):
            yield from rec(i+1,r-t*vals[i],ms+[t])
    return set(rec(0,total,[]))

expected={tuple(int(i//3==r) for i in range(9)) for r in range(3)}
for trial in range(100000):
    rows=[]
    for profile in targets:
        # choose close even degrees, last determined by total
        K=[2*(round(N*float(x)/2)+rng.randrange(-12,13)) for x in profile[:2]]
        K.append(2*N-sum(K));rows.append(tuple(K))
    vals=sum(rows,())
    if len(set(vals))!=len(vals) or not all(2<K<N-1 for K in vals): continue
    if coeffs(vals,2*N)==expected: break
else: raise AssertionError('no valid integer family found')
print('N',N,'distinct even degrees',rows,'trials',trial+1)
print('exact degree-budget multiplicity vectors:',sorted(coeffs(vals,2*N)))
# q=3 count: for each ordering, L-w_middle+1 times; 2 permutations per middle.
B=[]
for row in rows:
    L=N-3;ws=[K-2 for K in row]
    assert sum(ws)==2*L and all(w<=L for w in ws)
    b=2*sum(L-w+1 for w in ws); assert b==2*N
    B.append(b)
# positive multipliers 1, 2, 3 on every new degree in respective families.
multipliers=[1,2,3]
weights=[B_r*x**3 for B_r,x in zip(B,multipliers)]
p=[Fraction(w,sum(weights)) for w in weights]
assert p==[Fraction(1,36),Fraction(8,36),Fraction(27,36)]
print('exact sector sizes',B,'exact conditional family mixture',p)
print('PASS: finite common-scale relation exclusion and independently prescribed three-sector mass ratio')
