"""Exact finite geometry and neighbor automaton for the fixed K120 S-tetromino subdivision."""
from itertools import product
A=((-1,-2),(2,0))
D={(0,1),(1,0),(1,1),(2,0)}
p=(3,0)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def mat(v):return (-v[0]-2*v[1],2*v[0])
def residue(v):return ((2*v[1])%4,(-2*v[0]-v[1])%4)
# adjugate of A = [[0,2],[-2,-1]]
reps={residue(v):v for v in D}
assert len(reps)==4
def owner(v):
 d0=reps[residue(v)];x,y=sub(v,d0)
 assert (2*y)%4==(-2*x-y)%4==0
 return (2*y//4,(-2*x-y)//4)
sides={}
for x,y in D:
 for dx,dy in [(1,0),(0,1),(-1,0),(0,-1)]:
  t=owner((x+dx,y+dy))
  if t==(0,0):continue
  if dx==1: e=((x+1,y),(x+1,y+1))
  elif dx==-1:e=((x,y),(x,y+1))
  elif dy==1:e=((x,y+1),(x+1,y+1))
  else:e=((x,y),(x+1,y))
  sides.setdefault(t,set()).add(tuple(sorted(e)))
def path_edges(v):return {tuple(sorted(e)) for e in zip(v,v[1:])}
assert sides=={
 (1,0):path_edges([(0,2),(1,2),(2,2)]),
 (-1,0):path_edges([(1,0),(2,0),(3,0)]),
 (0,1):path_edges([(0,2),(0,1),(1,1),(1,0)]),
 (0,-1):path_edges([(3,0),(3,1),(2,1),(2,2)])
}
corners={p,add(p,mat((1,0))),add(p,mat((0,1))),add(p,mat((1,1)))}
assert corners=={(3,0),(2,2),(1,0),(0,2)}
vertices={add(d,e) for d in D for e in product((0,1),repeat=2)}
for x,y in vertices:
 vals=[owner((x+dx,y+dy)) for dx,dy in [(-1,-1),(0,-1),(0,0),(-1,0)]]
 if (x,y) in corners:
  assert len(set(vals))==4
  assert max(v[0] for v in vals)-min(v[0] for v in vals)==1
  assert max(v[1] for v in vals)-min(v[1] for v in vals)==1
  assert all(sum(abs(vals[i][j]-vals[(i+1)%4][j]) for j in (0,1))==1 for i in range(4))
 else:
  assert len(set(vals))==2
  assert sum(abs(v) for v in next(v for v in vals if v!=(0,0)))==1
print('PASS complete residues, exact four side chains, corners and all 10 vertex owner sets')
Q=lambda v:4*v[0]**2+2*v[0]*v[1]+4*v[1]**2
for v in [(1,0),(0,1),(1,1)]: assert Q(mat(v))==4*Q(v)
assert max(Q(sub(a,b)) for a,b in product(D,repeat=2))==16
# Q >=3|v|_2^2 => Q<=16 implies both coordinates <=2 in magnitude
V={v for v in product(range(-2,3),repeat=2) if v!=(0,0) and Q(v)<=16}
def edges(v,V):
 return [(add(mat(v),sub(d1,d0)),d0,d1) for d0,d1 in product(D,repeat=2) if add(mat(v),sub(d1,d0)) in V]
assert all(add(mat(v),sub(d1,d0))!=(0,0) for v,d0,d1 in product(V,D,D))
while True:
 W={v for v in V if edges(v,V)}
 if W==V:break
 V=W
assert V==set(product((-1,0,1),repeat=2))-{(0,0)}
for v in V:
 if v[0] and v[1]:
  es=edges(v,V);assert len(es)==1
  assert es[0][0][0] and es[0][0][1]
print('PASS exact neighbor automaton: eight Moore neighbors, each diagonal has a single diagonal transition')
for v in sorted(V):print(v,'->',edges(v,V))
