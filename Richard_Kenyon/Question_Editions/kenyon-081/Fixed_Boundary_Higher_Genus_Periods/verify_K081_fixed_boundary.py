"""Exact rational certificates for the fixed boundary choice.
The main proof is a uniform inequality for every odd D>=3;
these checks reproduce its input constants and polygon computations.
"""
from fractions import Fraction as F
from math import gcd
for D in range(3,1002,2):
    c=F(1,(100*D)**3)
    dmax=c/(D-2)
    a0=F(D-2,D-1)
    assert a0>=F(1,2)
    assert dmax<=c
    assert dmax<=1-a0-F(1,2*(D-1))
    assert c<1
    r_plus_lower=F(D,4*(D-1))
    r_minus_upper=F(1,50)
    assert r_plus_lower>F(1,4)>r_minus_upper
    assert D<2**(2*(D-1))
    poly=[(0,0),(0,1),(D,0),(D,-1)]
    edges=[(q[0]-p[0],q[1]-p[1]) for p,q in zip(poly,poly[1:]+poly[:1])]
    B=sum(gcd(abs(x),abs(y)) for x,y in edges)
    index=abs(edges[0][0]*edges[1][1]-edges[0][1]*edges[1][0])
    A2=abs(sum(p[0]*q[1]-p[1]*q[0] for p,q in zip(poly,poly[1:]+poly[:1])))
    assert (B,index,A2//2)==(4,D,D)
    assert (A2-B)//2+1==D-1
print("PASS 500 odd D=3..1001, exact rational bounds, index, Pick genus, degree obstruction")
