#!/usr/bin/env python3
from itertools import product,combinations
from collections import Counter
P=[
((0,1),(2,3),(4,5)),
((0,1),(2,5),(4,3)),
((0,3),(2,1),(4,5)),
((0,5),(2,1),(4,3)),
((0,5),(2,3),(4,1))]
pair=lambda c,i:int(all(c[a]==c[b] for a,b in P[i]))
tests=[(0,0,1,1,2,2),(0,0,1,2,2,1),(0,1,1,0,2,2),
       (0,1,1,2,2,0),(0,2,1,1,2,0),(0,2,1,0,2,1)]
witness=[tests[0],(0,0,1,0,0,1),(0,1,1,0,1,1),tests[3],(0,1,0,0,1,0)]
def W(n,c):
 return sum(all(x[j]!=c[2*j] and x[(j+1)%3]!=c[2*j+1] and
    {x[j],c[2*j]}=={x[(j+1)%3],c[2*j+1]} for j in range(3))
    for x in product(range(n),repeat=3))
def Wp(n,c):return W(n,c[1:]+c[:1])
for n in range(4,21):
 for i,c in enumerate(tests):
  assert [pair(c,j) for j in range(5)]==[int(i==j) for j in range(5)]
  assert W(n,c)==[n-3,1,1,0,1,1][i]
  assert Wp(n,c)==[0,1,1,n-3,1,1][i]
 for i,c in enumerate(witness):
  assert pair(c,i)==1 and W(n,c)-(n-3)*pair(c,0)==0
 assert W(n,(0,)*6)-(n-3)==2
 print(n,'six coordinate tests and five zero witnesses PASS')

# independent enumeration of all edge-color sets on the rank-four hexagon
def direct(n,parity):
 colors=set(range(n))
 sets=[list(map(set,combinations(colors,n-2 if i%2==parity else 1))) for i in range(6)]
 out=Counter()
 for es in product(*sets):
  if any(es[i-1]&es[i] for i in range(6)):continue
  bc=tuple(next(iter(colors-es[i-1]-es[i])) for i in range(6))
  out[bc]+=1
 return out
a,b=direct(4,0),direct(4,1)
for c in product(range(4),repeat=6):
 assert a[c]==W(4,c) and b[c]==Wp(4,c)
 assert a[c]-b[c]==pair(c,0)-pair(c,3)
 assert a[c]-pair(c,0)>=0
print('rank 4 all 4096 boundary words, direct subset enumeration PASS')
