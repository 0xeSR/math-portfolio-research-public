#!/usr/bin/env python3
from functools import lru_cache
from itertools import product
from math import lcm
D=[(1,0),(-1,0),(0,1),(0,-1)]
for width in [4,6]:
 B=[(x,y) for x,y in product(range(width),repeat=2) if (x+y)%2==0]
 W=[(x,y) for x,y in product(range(width),repeat=2) if (x+y)%2==1]
 wi={w:i for i,w in enumerate(W)}
 neigh=[[(wi[((x+dx)%width,(y+dy)%width)],(dx,dy)) for dx,dy in D] for x,y in B]
 for d in D:
  @lru_cache(None)
  def dp(i,mask):
   if i==len(B):return (0,1)
   best=-10000;count=0
   for j,s in neigh[i]:
    if mask>>j&1:continue
    sub,num=dp(i+1,mask|(1<<j))
    if num==0:continue
    val=sub+sum(a*b for a,b in zip(s,d))
    if val>best:best,count=val,num
    elif val==best:count+=num
   return best,count
  assert dp(0,0)==(len(B),1)
 print('width',width,'all four directional perfect matching maxima unique')
for n in range(4,21):
 for m in product(range(1,n-2),repeat=3):
  m=(*m,n-sum(m))
  if m[-1]<=0:continue
  L=lcm(*m)
  P=[tuple(L//k*x for x in d) for k,d in zip(m,D)]
  assert tuple(sum(k*p[i] for k,p in zip(m,P)) for i in range(2))==(0,0)
  for d,p,k in zip(D,P,m):
   v=[sum(a*b for a,b in zip(p,s)) for s in D]
   assert max(v)==L//k and v.count(max(v))==1 and v[D.index(d)]==max(v)
print('all positive directions through rank 20: determinant one and strict maxima PASS')
