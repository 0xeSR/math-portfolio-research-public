"""Independent verifier: start entirely from saved explicit rectangle coordinates,
use exact dyadic root isolation for signs, and separately reconstruct network
constants via SymPy DomainMatrix solve (no prior graph checker imported)."""
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
from math import isqrt
import json
import sympy as sp

p=Path(__file__).resolve().parent.parent/'combinatorics'/'K023_interior_counterexample_coordinates.json'
data=json.loads(p.read_text())
A,B,C=data['root_polynomial']
disc=B*B-4*A*C
assert A>0 and B>0 and C<0<A+B+C
assert isqrt(disc)**2<disc<(isqrt(disc)+1)**2
# Exact dyadic interval for the unique root in (0,1), with rational signs only.
lo,hi=F(0),F(1)
for _ in range(256):
    m=(lo+hi)/2
    val=A*m*m+B*m+C
    assert val!=0
    if val<0:lo=m
    else:hi=m
assert A*lo*lo+B*lo+C<0<A*hi*hi+B*hi+C
Z=(F(0),F(0)); ONE=(F(1),F(0)); R=(F(0),F(1))
pair=lambda x:tuple(map(F,x))
def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def minus(a,b):return (a[0]-b[0],a[1]-b[1])
def times(a,b):
    return (a[0]*b[0]-a[1]*b[1]*F(C,A),
            a[0]*b[1]+a[1]*b[0]-a[1]*b[1]*F(B,A))
def sg(a):
    if a==Z:return 0
    u,v=sorted([a[0]+a[1]*lo,a[0]+a[1]*hi])
    if u>0:return 1
    if v<0:return -1
    raise AssertionError(('interval failed to resolve sign',a))
def lt(a,b):return sg(minus(b,a))>0
def le(a,b):return sg(minus(b,a))>=0
rows=data['tile_coordinates'];assert len(rows)==54
coords=[]
total=Z
for t in rows:
    x,y,X,Y=[pair(t[n]) for n in ('x_min','y_min','x_max','y_max')]
    assert le(Z,x) and lt(x,X) and le(X,R)
    assert le(Z,y) and lt(y,Y) and le(Y,ONE)
    a,b=minus(X,x),minus(Y,y)
    total=plus(total,times(a,b))
    if t['type']=='square':assert a==b
    else:
        assert t['type']=='rectangle'
        assert a==times(R,b)
        assert lt(Z,x) and lt(X,R) and lt(Z,y) and lt(Y,ONE)
        alpha=pair(data['alpha_pair'])
        assert b==alpha
    coords.append((x,y,X,Y))
assert total==R
assert sum(t['type']=='square' for t in rows)==53
for (x,y,X,Y),(u,v,U,V) in combinations(coords,2):
    assert le(X,u) or le(U,x) or le(Y,v) or le(V,y)
# Direct check alpha equals 1/(Q+A*r) and strict golden comparison.
Q=248764662247
assert times(alpha,(F(Q),F(A)))==ONE
assert lt(Z,alpha) and lt(alpha,(F(1,Q),F(0)))
assert 13**53<Q*8**53 and 5*8**2<18**2 # sqrt(5)<9/4, hence phi<13/8
print("PASS independent direct exact dyadic sign verifier: 54 positive tiles, 1431 disjoint pairs, area, same-orientation interior hole, alpha and golden comparison.")

# Separate reconstruction of Laplacian in column-major labels.
N=33
def j(i,k):return 3*i+k
links=[(j(i,k),j(i+1,k)) for i in range(10) for k in range(3)]
links += [(j(i,k),j(i,k+1)) for i in range(11) for k in range(2)]
links += [(j(10,0),j(10,1))]
L=sp.zeros(N)
for a,b in links:
    L[a,a]+=1;L[b,b]+=1;L[a,b]-=1;L[b,a]-=1
internal=[i for i in range(N) if i not in [0,2]]
M=L.extract(internal,internal)
c=-L.extract(internal,[0]);w=sp.zeros(31,1)
w[internal.index(1)]=1;w[internal.index(4)]=-1
# independent fraction-free solver
Y=M.inv(method='DM')*c;Zp=M.inv(method='DM')*w
assert M*Y==c and M*Zp==w
delta=(w.T*Y)[0]
res=(w.T*Zp)[0]
conductance=L[0,0]+(L.extract([0],internal)*Y)[0]
assert delta==sp.Rational(-1,Q)
assert res==sp.Rational(A,Q)
assert conductance==sp.Rational(-C,Q)
assert 1-conductance*res-delta**2==sp.Rational(B,Q)
print("PASS independently reconstructed exact 31×31 Dirichlet matrix, DomainMatrix inverse, Delta, C0, R, fixed-point polynomial.")
