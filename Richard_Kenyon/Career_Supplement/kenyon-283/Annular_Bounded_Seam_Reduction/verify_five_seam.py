#!/usr/bin/env python3
from itertools import product, combinations
from collections import Counter, defaultdict
from functools import lru_cache
import sys

def canon(a):
 d={}
 return tuple(d.setdefault(x,len(d)) for x in a)
def key(a):
 # orientation group symmetry: sorted tuple of pos and neg count by colors
 return tuple(sorted((a[:3].count(c),a[3:].count(c)) for c in set(a)))
keys=sorted(set(key(a) for a in product(range(5),repeat=5)))
idx={x:i for i,x in enumerate(keys)}
print('keys',keys, len(keys))
def reps(n,k):
 return [a for a in product(range(k),repeat=n) if canon(a)==a]
def pats(n):
 return [a for a in product(range(n),repeat=n) if canon(a)==a]
def blocks(a):return [tuple(i for i,c in enumerate(a) if c==j) for j in sorted(set(a))]
def expv(a,k,p):
 return tuple(sorted(a[:p].count(i)-a[p:].count(i) for i in range(k)))

def mul(a,b):
 z=Counter()
 for x,v in a.items():
  for y,w in b.items(): z[tuple(i+j for i,j in zip(x,y))]+=v*w
 return z
@lru_cache(None)
def elemprod(k,parts):
 z=Counter({(0,)*k:1})
 for part in parts:
  e=Counter({tuple(int(i in s) for i in range(k)):1 for s in map(set,combinations(range(k),part))})
  z=mul(z,e)
 return z
from itertools import permutations
@lru_cache(None)
def orbit_to_e(k,vec,q):
 x=tuple(v+q for v in vec)
 z=Counter({x:1 for x in set(permutations(x))})
 ans=Counter()
 while z:
  lead=max(z);v=z[lead]
  parts=tuple(sorted(i for i in range(1,k+1) for _ in range(lead[i-1]-(lead[i] if i<k else 0))))
  assert all(x>=0 for x in lead) and v
  ans[parts]+=v
  z.subtract({x:c*v for x,c in elemprod(k,parts).items()})
  z=Counter({x:c for x,c in z.items() if c})
 return ans

def rows_cone(k,free,other,base):
 p=sum(i<3 for i in free);q=len(free)-p
 by_exp=defaultdict(Counter)
 # coefficients of one fixed monomial, not summed over orbit
 for a in product(range(k),repeat=len(free)):
  vv=tuple(a[:p].count(i)-a[p:].count(i) for i in range(k));vec=tuple(sorted(vv))
  if vv!=vec:continue
  u=list(base)
  for j,x in zip(free,a):u[j]=x
  by_exp[vec][idx[key(tuple(u))]]+=1
 rows=defaultdict(Counter)
 for vec,row in by_exp.items():
  for parts,z in orbit_to_e(k,vec,q).items(): rows[parts].update({x:z*v for x,v in row.items()})
 return [dict(v) for v in rows.values() if any(v.values())]
ineq=[];eq=[];nv=len(keys); ys={}
# all subsets of seam positions free for k colors, all fixed other positions partitions in remaining r-k
for k in range(2,5):
 for free0 in range(1,1<<5):
  free=tuple(i for i in range(5) if free0>>i&1)
  other=tuple(i for i in range(5) if not free0>>i&1)
  for a in reps(len(other),5-k):
   base=[None]*5
   for i,c in zip(other,a):base[i]=c+k
   ineq.extend(rows_cone(k,free,other,base))
   if k!=2:continue
   # exact orbit conic decomposition of flip blocks for free pair colors
   otherkey=tuple(a)
   kfree=len(free);p=sum(i<3 for i in free)
   patterns=list(product([0,1],repeat=kfree))
   orbits=set()
   for part in pats(kfree):
    bl=blocks(part)
    for a in patterns:
     if any(abs(sum((1 if i<p else -1)*(1 if a[i]==0 else -1) for i in s))>1 for s in bl):continue
     orbit=frozenset(tuple(a[i]^sign[part[i]] for i in range(kfree)) for sign in product([0,1],repeat=len(bl)))
     orbits.add(orbit)
   orbits=sorted(orbits,key=lambda o:tuple(sorted(o)))
   offset=nv;nv+=len(orbits)
   for j,o in enumerate(orbits):ys[(free,otherkey,o)]=offset+j
   for a in patterns:
    u=list(base)
    for j,x in zip(free,a):u[j]=x
    row={idx[key(tuple(u))]:-1}
    for j,o in enumerate(orbits):
     if a in o:row[offset+j]=1
    eq.append(row)

# Fix the pair of color matchings up to alternating flips, then all residual
# colorings must be elementary positive under arbitrary restrictions to ≤3 colors.
pairs=set((u,o) for u,a,o in ys)
for u,o in sorted(pairs,key=lambda uo:(uo[0],tuple(sorted(uo[1])))):
 other=tuple(i for i in range(5) if i not in u)
 for k in [2,3]:
  for ffmask in range(1,1<<len(other)):
   free=tuple(i for j,i in enumerate(other) if ffmask>>j&1)
   fixed=tuple(i for i in other if i not in free)
   p=sum(i<3 for i in free);q=len(free)-p
   for b in reps(len(fixed),3-k):
    base=[None]*5
    for i,c in zip(fixed,b):base[i]=c+k
    by_exp=defaultdict(Counter)
    for a in product(range(k),repeat=len(free)):
     vv=tuple(a[:p].count(i)-a[p:].count(i) for i in range(k))
     if vv!=tuple(sorted(vv)):continue
     bb=base[:]
     for j,x in zip(free,a):bb[j]=x
     yy=ys[(u,canon([bb[i] for i in other]),o)]
     by_exp[vv][yy]+=1
    rows=defaultdict(Counter)
    for vec,row in by_exp.items():
     for parts,z in orbit_to_e(k,vec,q).items():rows[parts].update({x:z*v for x,v in row.items()})
    ineq.extend(dict(v) for v in rows.values() if any(v.values()))
print('vars',nv,'eqs',len(eq),'ineqs',len(ineq))

# construct full elementary coefficient linear function at rank5 by same no specialization
obj_rows=defaultdict(Counter)
for vec,row in []:pass
full_by_exp=defaultdict(Counter)
for a in product(range(5),repeat=5):
 vv=tuple(a[:3].count(i)-a[3:].count(i) for i in range(5))
 if vv!=tuple(sorted(vv)):continue
 full_by_exp[vv][idx[key(a)]]+=1
for vec,row in full_by_exp.items():
 for parts,z in orbit_to_e(5,vec,2).items():obj_rows[parts].update({x:z*v for x,v in row.items()})

# Actual count variables are per particular seam assignment of color names.
# For artificial rank R compute G,H,I with exact order multiplicities:
# A=1, B=2, C=3, D=6, E=6, F=12 times the corresponding keys.
# G_a: aaa, ab ->2; G_b: aab,bb ->3; G3: aac,bc->6.
# H_a: aac,ab ->6; H_b: acb,bb->6; H3: acd,bd->12.
# I0: aaa,aa->1; I1: aab,ab->6; I2: abb,bb->3; I3: abc,bc->12.
def count(pos,neg):
 return Counter({idx[key(tuple(pos)+tuple(neg))]:
                  len(set(permutations(pos)))*len(set(permutations(neg)))})
def wrow(R):
 A=count([0,0,0],[1,1]); B=count([0,0,0],[1,2]); C=count([0,0,2],[1,1])
 D=count([0,0,2],[1,3]); E=count([0,2,3],[1,1]); F=count([0,2,3],[1,4])
 G=Counter(); G.update(count([0,0,0],[1,0]));G.update(count([0,0,1],[1,1]))
 G.update({j:(R-2)*v for j,v in count([0,0,2],[1,2]).items()})
 H=Counter();H.update({j:2*v for j,v in count([0,0,2],[0,1]).items()});H.update(count([0,2,1],[1,1]))
 H.update({j:(R-3)*v for j,v in count([0,2,3],[1,3]).items()})
 I=Counter();I.update(count([0,0,0],[0,0]));I.update({j:(R-1)*v for j,v in count([0,0,2],[0,2]).items()});I.update({j:(R-1)*v for j,v in count([0,2,2],[2,2]).items()})
 I.update({j:((R-1)*(R-2)//2)*v for j,v in count([0,2,3],[2,3]).items()})
 w=Counter()
 for m,fac in [(A,-1),(B,1),(C,-R+2),(D,2*R-3),(E,R-1),(F,(R*R-5*R+4)//2),(G,-1),(H,-R+1),(I,1)]:
  w.update({j:fac*v for j,v in m.items()})
 return w
assert all(wrow(5)[j]==obj_rows[(1,5,5)][j] for j in range(len(keys)))
w1=wrow(6);w1.subtract(wrow(5))
w2=wrow(7);w2.subtract(wrow(6));w2.subtract(wrow(6));w2.update(wrow(5))
obj_rows['w_difference']=w1;obj_rows['w_second_difference']=w2
u=count([0,0,2],[1,2]);u.subtract(count([0,0,2],[1,3]))
v=count([0,2,3],[1,3])
for m,fac in [(count([0,0,2],[1,2]),-2),(count([0,0,2],[1,3]),2),(count([0,2,3],[1,4]),-1)]:
 v.update({j:fac*t for j,t in m.items()})
obj_rows['u_difference']=u;obj_rows['v_difference']=v
print('objective rows',obj_rows.keys())
# all nonnegative row coefficients (trivial) skip.
from fractions import Fraction
import json, pathlib, sys
certpath=pathlib.Path(__file__).with_name('five_seam_certificate.json')
create='--generate' in sys.argv
cert={} if create else json.loads(certpath.read_text())
if create:
 import numpy as np
 from scipy.optimize import linprog
 from scipy.sparse import lil_matrix
 Ae=lil_matrix((len(eq)+1,nv));be=np.zeros(len(eq)+1)
 for i,row in enumerate(eq):
  for j,v in row.items():Ae[i,j]=v
 for j in range(len(keys)):Ae[-1,j]=1
 be[-1]=1
 Au=lil_matrix((len(ineq),nv));bu=np.zeros(len(ineq))
 for i,row in enumerate(ineq):
  for j,v in row.items():Au[i,j]=-v
 Ae=Ae.tocsr();Au=Au.tocsr()
for part,row in obj_rows.items():
 if min(row.values(),default=0)>=0:continue
 if create:
  c=np.zeros(nv)
  for j,v in row.items():c[j]=v
 label=str(part)
 if create:
  out=linprog(c,A_eq=Ae,b_eq=be,A_ub=Au,b_ub=bu,method='highs')
  assert out.success and abs(out.fun)<1e-8,(part,out.fun)
  assert abs(out.eqlin.marginals[-1])<1e-8
  cert[label]={'eq':[(i,str(Fraction(float(t)).limit_denominator(100000))) for i,t in enumerate(out.eqlin.marginals[:-1]) if abs(t)>1e-9],
               'ineq':[(i,str(Fraction(float(-t)).limit_denominator(100000))) for i,t in enumerate(out.ineqlin.marginals) if abs(t)>1e-9]}
 proof=cert[label]
 total=Counter()
 for typ,rows in [('eq',eq),('ineq',ineq)]:
  for i,t in proof[typ]:
   f=Fraction(t)
   assert typ=='eq' or f>=0
   total.update({j:f*v for j,v in rows[i].items()})
 assert all(row.get(j,0)-total[j]>=0 for j in range(nv)),label
 print(label,'EXACT PASS',len(proof['eq']),len(proof['ineq']))
if create:certpath.write_text(json.dumps(cert,indent=2)+'\n')
