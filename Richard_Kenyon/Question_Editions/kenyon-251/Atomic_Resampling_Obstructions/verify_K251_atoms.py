from fractions import Fraction as F
from itertools import combinations_with_replacement
X={'x':F(5,4),'a':F(5,3),'b':F(17,8),'c':F(13,5),'d':F(503,128)}
targets={'R':F(25),'B':F(78961,3600),'T':F(543169,90000),'E':F(21025,4096)}
out={v:[] for v in targets}
for p,q in combinations_with_replacement(X,2):
 for z in X:
  u,v,w=X[p],X[q],X[z]
  y=(w+u*v)**2/((u*u-1)*(v*v-1))
  for tag,tar in targets.items():
   if y==tar:out[tag].append((p,q,z))
assert out=={'R':[('x','x','x')],'B':[('x','a','c'),('x','b','d')],'T':[('a','b','c')],'E':[('a','a','x')]}
print('All 75 exact rational triples checked:',out)
