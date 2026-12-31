"""Exact rational arithmetic and independent geometric diagnostic of explicit embeddings."""
from fractions import Fraction as Q
from itertools import product
import math,cmath
rows=[((3,2,2,2,2),(80,Q(200,3),Q(200,3),Q(200,3),80)),
      ((3,2,3,2,1),(78,78,78,62,64)),
      ((3,1,3,1,3),(66,66,66,66,96)),
      ((3,2,3,2,0),(79,79,79,Q(123,2),Q(123,2))),
      ((3,1,3,3,0),(68,68,100,62,62)),
      ((3,3,0,3,0),(100,65,65,65,65)),
      ((3,3,3,2),(100,100,80,80))]
for p,g in rows:
    assert sum(g)==360 and min(g)>60
    pts=[0j]; E=set();angle=0
    for k,gap in zip(p,g):
        a=cmath.exp(1j*math.radians(float(angle))); idx=len(pts);pts.append(a);E.add((0,idx))
        # A concrete small outward perturbation for diagnostics, not used in proof.
        angles={0:[],1:[0],2:[-30.01,30.01],3:[-60.01,0,60.01]}[k]
        for v in angles:
            new=len(pts);pts.append(a+a*cmath.exp(1j*math.radians(v)));E.add((idx,new))
        angle+=gap
    d=min(abs(pts[i]-pts[j]) for i in range(len(pts)) for j in range(i+1,len(pts)) if (i,j) not in E)
    assert d>1
    print(p,'nonedge distance diagnostic',d)
maxP=[tuple(sorted(p,reverse=True)) for p,_ in rows[:6]]
count=0
for p in product(range(4),repeat=5):
    if list(p)!=sorted(p,reverse=True):continue
    r=sum(v>0 for v in p);s=sum(p)
    if r==5 and s>11 or r==4 and s>10:continue
    assert any(all(x>=y for x,y in zip(q,p)) for q in maxP);count+=1
assert Q(314,100)*Q(11,120)-(Q(22,7)*Q(11,120))**3/6>Q(7,25)
assert Q(314,100)*Q(7,72)-(Q(22,7)*Q(7,72))**3/6>Q(3,10)
assert 2*(1-(Q(22,7)/12)**2/2)>Q(19,10)
assert Q(17,10)**2<3
assert 4*Q(17,10)*Q(19,10)*Q(7,25)**2>1
assert 4*3*Q(3,10)**2>1
print('All exact profile and arithmetic checks passed; allowed sorted profiles:',count)
