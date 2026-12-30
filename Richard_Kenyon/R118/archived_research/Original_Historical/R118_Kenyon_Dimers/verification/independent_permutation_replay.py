from itertools import permutations
from fractions import Fraction as F
# Independently encode the exact recovered 6x6 matrix, pairs a,b in Q[s]/(s^2+5).
W=[ [(-1,-1),(1,-1),(2,0),(0,0),(0,0),(0,0)],
    [(1,-1),(-1,-1),(0,0),(2,0),(0,0),(0,0)],
    [(2,0),(0,0),(1,0),(-1,0),(2,0),(0,0)],
    [(0,0),(2,0),(-1,0),(1,0),(0,0),(2,0)],
    [(0,0),(0,0),(2,0),(0,0),(-1,1),(1,1)],
    [(0,0),(0,0),(0,0),(2,0),(1,1),(-1,1)] ]
zero=(0,0)
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def neg(x):return (-x[0],-x[1])
def sub(x,y):return add(x,neg(y))
def mul(x,y):return (x[0]*y[0]-5*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def div(x,y):
 d=y[0]*y[0]+5*y[1]*y[1];return mul(x,(F(y[0],d),F(-y[1],d)))
def sm(xs):
 r=zero
 for x in xs:r=add(r,x)
 return r
E=[(i,j) for i in range(6) for j in range(6) if W[i][j]!=zero]
P=[]
for p in permutations(range(6)):
 v=(1,0)
 for i,j in enumerate(p):v=mul(v,W[i][j])
 if v!=zero:P.append((p,v))
assert len(E)==20 and len(P)==32
Z=sm(v for p,v in P);assert Z==(512,0)
S={e:sm(v for p,v in P if p[e[0]]==e[1]) for e in E}
n={e:sum(p[e[0]]==e[1] for p,v in P) for e in E}
assert all(S[e]==(16*n[e],0) for e in E)
assert all(n[e] in (8,12) for e in E)
C=[[sub(div(sm(v for p,v in P if p[e[0]]==e[1] and p[f[0]]==f[1]),Z),mul(div(S[e],Z),div(S[f],Z))) for f in E] for e in E]
rank=0
for j in range(len(E)):
 i=next((i for i in range(rank,len(E)) if C[i][j]!=zero),None)
 if i is None:continue
 C[i],C[rank]=C[rank],C[i]
 q=C[rank][j];C[rank]=[div(x,q) for x in C[rank]]
 for i in range(len(E)):
  if i==rank:continue
  q=C[i][j]; C[i]=[sub(x,mul(q,y)) for x,y in zip(C[i],C[rank])]
 rank+=1
assert rank==9
assert div(mul(W[0][0],W[2][2]),mul(W[0][2],W[2][0]))==(F(-1,4),F(-1,4))
print("PASS 720 permutations, 32 covers, 20 edge marginals, partition functions 512 and 32, exact Jacobian rank 9, non-real gauge ratio (-1-sqrt(-5))/4.")
