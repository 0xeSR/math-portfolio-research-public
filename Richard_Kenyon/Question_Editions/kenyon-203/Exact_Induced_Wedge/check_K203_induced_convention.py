#!/usr/bin/env python3
"""Exact integer finite diagnostic of induced domain, pins, gate equivalence and boundary incidence."""
from itertools import product
from random import Random
from collections import defaultdict
rng=Random(2310)
def make_p(m):
 p={(i,j) for i in range(-m,m+1) for j in range(max(0,i),i+2*m+1)}
 neigh=lambda v:[(v[0]+a,v[1]+b) for a,b in [(1,0),(0,1),(-1,0),(0,-1)]]
 core={v for v in p if all(w in p for w in neigh(v))}
 expected={(i,j) for i in range(-m+1,m) for j in range(max(1,i+1),i+2*m)}
 assert core==expected
 A={(i-1,j-1) for i,j in core} # bottom-left of full interaction square
 V={ (x+a,y+b) for x,y in A for a,b in product((0,1),repeat=2)}
 # boundary vertices of full square mesh
 I={ (x,y) for x,y in V if all((x-a,y-b) in A for a,b in product((0,1),repeat=2))}
 B=V-I
 return p,core,A,V,I,B
def pins(m,h,rev):
 P={}
 def setp(x,y,v):
  assert (x,y) not in P or P[x,y]==v
  P[x,y]=v
 f=lambda k:max(0,k-1)
 for x in range(-m,1):setp(x,0,0)
 for k in range(0,m-1):
  setp(k,k,f(k));setp(k,k+1,f(k+1) if rev else f(k));setp(k+1,k+1,f(k+1))
 for k in range(-m,m-2):
  setp(k,k+2*m,h[k]);setp(k+1,k+2*m,h[k+1] if rev else h[k]);setp(k+1,k+1+2*m,h[k+1])
 setp(m-2,3*m-2,h[m-2]);setp(m-1,3*m-2,h[m-2])
 for y in range(0,m+1):setp(-m,y,0)
 for y in range(m-1,3*m-1):setp(m-1,y,m-2)
 return P
def path(x,y,a,b):return x+a,y+b
def test(m,h,rev):
 p,core,A,V,I,B=make_p(m); P=pins(m,h,rev); assert set(P)==B
 for (x,y),a in P.items():
  for (u,v),b in P.items():
   if x<=u and y<=v:assert a<=b,("comparison",m,rev,(x,y),a,(u,v),b)
 # boundary terminal incidence: exactly adjacent dual vertex difference
 for (i,j) in p-core:
  bs=[]
  for dx,dy in [(1,0),(-1,0),(0,1),(0,-1)]:
   if (i+dx,j+dy) not in core:continue
   if dx==1:a,b=(i,j-1),(i,j)
   elif dx==-1:a,b=(i-1,j-1),(i-1,j)
   elif dy==1:a,b=(i-1,j),(i,j)
   else:a,b=(i-1,j-1),(i,j-1)
   assert a in P and b in P
   bit=P[b]-P[a];assert bit in (0,1)
   bs.append(bit)
  assert sum(bs)<=1,("boundary degree",m,rev,(i,j),bs)
 # verify boundary-only chains cannot connect core-incoming side to core-outgoing side
 incoming={v for v in p-core if (v[0]+1,v[1]) in core or (v[0],v[1]-1) in core}
 outgoing={v for v in p-core if (v[0]-1,v[1]) in core or (v[0],v[1]+1) in core}
 for v in incoming:
  t=[v];seen={v}
  while t:
   x,y=t.pop()
   for w in [(x-1,y),(x,y+1)]:
    if w in p-core and w not in seen:
     assert w not in outgoing,("boundary-only through path",v,w)
     seen.add(w);t.append(w)
 # exact caps vs legality, random coin arrays and zero
 edges=[(v,w) for v in V for a,b in [(1,0),(0,1),(1,1)] if (w:=path(*v,a,b)) in V]
 # diagonal only if full or shares actual boundary diagonal condition; for mesh all ND edges if adjacent valid
 for sample in range(50):
  c={v:0 if sample==0 else rng.randrange(2) for v in A}
  H=dict(P)
  for v in sorted(I,key=lambda v:sum(v),reverse=rev):
   x,y=v
   if not rev: H[v]=max(H[x-1,y], H[x,y-1],H[x-1,y-1]+c[x-1,y-1])
   else:H[v]=min(H[x+1,y], H[x,y+1],H[x+1,y+1]-c[x,y])
  caps=True; good=True
  for v,w in edges:
   d=H[w]-H[v]; good &= (0<=d<=1)
   if (v in P if rev else w in P):caps &= d>=0
  for (x,y),z in c.items():
   sw=(x,y);e=(x+1,y);nn=(x,y+1);ne=(x+1,y+1)
   if rev: f0=min(H[e],H[nn],H[ne]-z); g0=H[sw]; caps &= (f0>=g0 if sw in P else True)
   else: f0=max(H[e],H[nn],H[sw]+z);g0=H[ne];caps &= (f0<=g0 if ne in P else True)
   good &= f0==g0
  assert caps==good,("gate",m,rev,sample,caps,good,H,P)
  if sample==0:assert caps,("zero coin infeasible",m,rev)
count=0
for m in range(3,18):
 for repeat in range(12):
  # h(-m)=0, h(m-2)=m-2; nondecreasing; h_k>=max(0,k).
  ticks=set(rng.sample(range(-m+1,m-1),m-2))
  h={k:sum(i<=k for i in ticks) for k in range(-m,m-1)}
  if any(h[k]<max(0,k) for k in h):continue
  for rev in (False,True):
   test(m,h,rev);count+=1
print("PASS",count,"pin specifications,",50*count,"coin arrays, exact boundary-incidence and induced-core checks")
