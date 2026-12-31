from itertools import product
from fractions import Fraction
from math import prod
def r(x,y): return Fraction([1,2,3][x%3],5)*Fraction([2,3][y%2],4)
def al(x): return Fraction([1,2,3][x%3],5)
def be(y): return Fraction([2,3][y%2],4)
def check(A,B,M):
 n=0
 for a in product(range(M+1),repeat=A*B):
  F=lambda i,j: a[(i-1)*B+j-1] if i>0 and j>0 else 0
  if any(F(i,j)<max(F(i-1,j),F(i,j-1)) for i in range(1,A+1) for j in range(1,B+1)):continue
  paths=[]
  vs=set(); corners=set()
  for k in range(1,M+1):
   x,y=A+k,k; step=[]
   for j in range(1,B+1):
    width=sum(F(i,j)>=k for i in range(1,A+1))
    while x>A+k-width:step.append('W');x-=1
    step.append('N');y+=1
   while x>k:step.append('W');x-=1
   x,y=A+k,k; verts=[(x,y)]; cr=[]
   for l,d in enumerate(step):
    if d=='W':x-=1
    else:y+=1
    verts.append((x,y))
    if l+1<len(step) and step[l]!=step[l+1]:cr.append((x,y))
   assert not (vs&set(verts))
   vs.update(verts);corners.update(cr);paths.append(step)
  empty={(i+F(i,j),j+F(i,j)) for i in range(1,A+1) for j in range(1,B+1)}
  assert len(empty)==A*B and not empty&vs,(A,B,M,a,empty&vs)
  births=[]
  for i in range(1,A+1):
   for j in range(1,B+1):
    births.extend((i+k-1,j+k-1) for k in range(max(F(i-1,j),F(i,j-1))+1,F(i,j)+1))
  actual=prod(r(x,y) for x,y in corners)*prod(1-r(x,y)**2 for x,y in empty)
  cand=prod(al(A+k)*be(B+k) for k in range(1,M+1))*prod(r(x,y)**2 for x,y in births)*prod(1-r(x,y)**2 for x,y in empty)/prod(r(A+k,k) for k in range(1,F(A,1)+1))/prod(r(k,B+k) for k in range(1,F(1,B)+1))
  assert actual==cand,(A,B,M,a)
  n+=1
 return n
for A,B,M in [(1,1,3),(1,3,3),(3,1,3),(2,2,3),(2,3,3),(3,2,2),(3,3,2)]:
 print(A,B,M,check(A,B,M))
