"""Independent verification of parametric macro coordinate certificates.
No original code imported. Check affine order at endpoints and area at three points;
derive denominator descent and contraction from integer Möbius data."""
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
from math import lcm,gcd
import json
data=json.loads((Path(__file__).parent.parent/'combinatorics'/'K023_interior_cantor_parametric_coordinates.json').read_text())
lo,hi=map(F,data['J']);rate=F(data['rate']);assert rate==F(19,50)
mid=(lo+hi)/2
assert rate<1 and rate**2-3*rate+1>0
z=(F(0),F(0))
def pair(a): return tuple(map(F,a))
def val(a,r):return a[0]+a[1]*r
def le(a,b):return all(val(a,t)<=val(b,t) for t in (lo,hi))
def lt(a,b):return all(val(a,t)<val(b,t) for t in (lo,hi))
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
intervals=[]
for m in data['macros']:
    C0,R,Delta=map(F,[m['C0'],m['R'],m['Delta']])
    W,D=pair(m['width_numerator']),pair(m['denominator'])
    assert W==(C0,C0*R+Delta**2) and D==(F(1),R)
    assert R>0 and abs(Delta)>0
    n=m['n'];rows=m['tile_coordinates_numerators'];assert len(rows)==n+1
    coords=[(t['type'],*[pair(t[k]) for k in ('x_min','y_min','x_max','y_max')]) for t in rows]
    assert sum(k=='square' for k,*_ in coords)==n
    for k,x,y,X,Y in coords:
        assert le(z,x) and lt(x,X) and le(X,W)
        assert le(z,y) and lt(y,Y) and le(Y,D)
        dx,dy=sub(X,x),sub(Y,y)
        if k=='square':assert dx==dy
        else:
            assert k=='rectangle' and lt(z,x) and lt(X,W) and lt(z,y) and lt(Y,D)
            assert dx==(F(0),abs(Delta)) and dy==(abs(Delta),F(0))
    for (_,x,y,X,Y),(_,u,v,U,V) in combinations(coords,2):
        assert le(X,u) or le(U,x) or le(Y,v) or le(V,y)
    # Area numerator is a degree<=2 polynomial; three distinct evaluations
    # ensure exact polynomial identity for all r. Normalize by common d(r)^2.
    for t in (lo,mid,hi):
        area=sum((val(X,t)-val(x,t))*(val(Y,t)-val(y,t)) for _,x,y,X,Y in coords)
        assert area==val(W,t)*val(D,t)
    f=lambda t:val(W,t)/val(D,t)
    assert lo<f(lo)<f(hi)<hi
    intervals.append((f(lo),f(hi)))
    assert 0<Delta**2/(1+R*lo)**2<1
    assert (abs(Delta)/(1+R*lo))**2*hi/lo<rate**n
    # Integer fractional-linear rewrite and denominator increase proof.
    scale=lcm(*[x.denominator for x in (*W,*D)])
    a,b,c,d=[int(x*scale) for x in (*W,*D)]
    det=b*c-a*d
    assert gcd(a,b,c,d)==1 and det>0 and c>det and d>=0
    print('PASS macro',m['multiplicity'],n,'squares, valid continuous parametric tiling, contraction, rate, integer determinant',det)
assert intervals[0][1]<intervals[1][0]
print('PASS disjoint image intervals; rational denominator strictly grows forward under both maps.')
