#!/usr/bin/env python3
# Pure standard-library coefficient checks. Each matrix entry is a polynomial
# in r of degree ≤5 by partitioning factor assignments according to the used
# zero-exponent color names. The claimed coefficient vector is degree ≤2.
# Thus checking r=5..12 (8 distinct ranks, degree at most 7) proves the identity.
from itertools import combinations, permutations
from collections import Counter

def mul(a,b):
 z=Counter()
 for x,v in a.items():
  for y,w in b.items():z[tuple(i+j for i,j in zip(x,y))]+=v*w
 return z

def e(r,k,j=1):
 return {tuple(j if i in s else 0 for i in range(r)):1 for s in map(set, combinations(range(r),k))}

def basis(r):
 a,b,c,f,g=e(r,1),e(r,2),e(r,3),e(r,1,-1),e(r,2,-1)
 aa=mul(a,a);ff=mul(f,f)
 return [mul(mul(aa,a),ff),mul(mul(aa,a),g),mul(mul(a,b),ff),mul(mul(a,b),g),mul(c,ff),mul(c,g),mul(aa,f),mul(b,f),a]

def coeff(r,A,B,C,D,E,F,G,H,I):
 return [A,B-2*A,C-3*A,D+6*A-3*B-2*C,E+3*A-3*C,
 F-6*A+3*B+6*C-3*D-2*E,G-B-C-(r-2)*D,
 H-2*G+2*B+2*C-E+(r-3)*(2*D-F),
 -A+B-(r-2)*C+(2*r-3)*D+(r-1)*E+(r-1)*(r-4)//2*F-G-(r-1)*H+I]

reps=[(3,-2),(3,-1,-1),(2,1,-2),(2,1,-1,-1),(1,1,1,-2),(1,1,1,-1,-1),(2,-1),(1,1,-1),(1,)]
for r in range(5,13):
 bs=basis(r);m=[[p.get(tuple(x)+(0,)*(r-len(x)),0) for p in bs] for x in reps]
 for j in range(9):
  y=[int(j==i) for i in range(9)]
  c=coeff(r,*y)
  assert [sum(t*v for t,v in zip(row,c)) for row in m]==y,(r,j)
 print('rank',r,'exact 9x9 identity PASS')
