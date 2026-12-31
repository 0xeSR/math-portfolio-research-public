from itertools import combinations,combinations_with_replacement
from fractions import Fraction
from collections import Counter

def det(M):
 a=[r[:] for r in M];n=len(a);s=1;p=1
 if n==0:return 1
 for k in range(n-1):
  if a[k][k]==0:
   j=next((j for j in range(k+1,n) if a[j][k]),None)
   if j is None:return 0
   a[k],a[j]=a[j],a[k];s=-s
  z=a[k][k]
  for i in range(k+1,n):
   for j in range(k+1,n): a[i][j]=(a[i][j]*z-a[i][k]*a[k][j])//p
  p=z
  for i in range(k+1,n):a[i][k]=0
 return s*a[-1][-1]

def minor(L, omit):
 return det([[v for j,v in enumerate(r) if j not in omit] for i,r in enumerate(L) if i not in omit])

stats=Counter();found=[]
for n in range(2,7):
 types=list(combinations(range(n),2))
 for m in range(n,7): # trees have integer resistance
  for E in combinations_with_replacement(types,m):
   L=[[0]*n for _ in range(n)]
   for u,v in E:
    L[u][u]+=1;L[v][v]+=1;L[u][v]-=1;L[v][u]-=1
   T=minor(L,{0})
   if T==0:continue
   stats['connected']+=1
   if T%8 and T%7:continue
   stats['candidate']+=1
   for u,v in types:
    F=minor(L,{u,v})
    if 8*F==7*T or 7*F==8*T:found.append((n,m,E,(u,v),Fraction(F,T)))
print(stats,'found',len(found));print(found[:20]);
