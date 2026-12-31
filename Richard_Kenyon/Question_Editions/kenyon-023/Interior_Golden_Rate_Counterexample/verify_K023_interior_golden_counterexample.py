"""Independent deterministic exact rational/algebraic certificate, standard Python only."""
from fractions import Fraction as F
from math import isqrt
from collections import deque
from pathlib import Path
import json

L=10
V=3*(L+1)
idx=lambda i,row:3*i+row
s,t=idx(0,0),idx(0,2)
u,v=idx(0,1),idx(1,1)
E=[];angles=[]
def edge(a,b,at_a,at_b):
    E.append((a,b));angles.append((at_a,at_b))
# Physical embedding is a 3-row rectangular grid, y=2-row.
for i in range(L):
    for row in range(3):edge(idx(i,row),idx(i+1,row),0,180)
for i in range(L+1):
    for row in range(2):edge(idx(i,row),idx(i,row+1),270,90)
# extra unit far rung drawn in exterior to its east
edge(idx(L,0),idx(L,1),275,85)
n=len(E)
assert n==53
unit_edges=E[:]
# Special edge parallel to the near middle horizontal one, slightly above.
edge(u,v,5,175); special=n
# Reference edge from source to sink outside west boundary.
edge(s,t,225,135); ref=n+1

Lap=[[0]*V for _ in range(V)]
for a,b in unit_edges:
    Lap[a][a]+=1;Lap[b][b]+=1;Lap[a][b]-=1;Lap[b][a]-=1
nodes=[i for i in range(V) if i not in (s,t)]
ix={a:j for j,a in enumerate(nodes)}
D=[[F(Lap[a][b]) for b in nodes] for a in nodes]
c=[F(-Lap[a][s]) for a in nodes]
q=[F(int(a==u)-int(a==v)) for a in nodes]
# exact simultaneous rational Gauss-Jordan; verify original equations
M=[row[:]+[ca,qa] for row,ca,qa in zip(D,c,q)]
for i in range(V-2):
    j=next(j for j in range(i,V-2) if M[j][i])
    M[i],M[j]=M[j],M[i]
    p=M[i][i];M[i]=[a/p for a in M[i]]
    for j in range(V-2):
        if j==i:continue
        p=M[j][i]
        if p:M[j]=[a-p*b for a,b in zip(M[j],M[i])]
y=[row[-2] for row in M]
z=[row[-1] for row in M]
assert all(sum(a*b for a,b in zip(row,y))==b for row,b in zip(D,c))
assert all(sum(a*b for a,b in zip(row,z))==b for row,b in zip(D,q))
Delta=y[ix[u]]-y[ix[v]]
R=z[ix[u]]-z[ix[v]]
C0=F(Lap[s][s])+sum(F(Lap[s][a])*y[ix[a]] for a in nodes)
Q=248764662247
assert Delta==F(-1,Q)
assert C0==F(201254839198,Q)
assert R==F(144924245989,Q)
A,B,C=144924245989,131518484438,-201254839198
assert [R,1-C0*R-Delta*Delta,-C0]==[F(A,Q),F(B,Q),F(C,Q)]
disc=B*B-4*A*C
assert disc==133963935038498814083132
rdisc=isqrt(disc)
assert rdisc==366010840055 and rdisc*rdisc<disc<(rdisc+1)**2
assert C<0 and A+B+C>0
# Since phi <13/8, exact integer comparison proves 1/Q < phi**(-53).
assert 13**53<Q*8**53

# The positive irrational root r of A*r²+B*r+C=0.
# Every algebraic coordinate is an exact pair a+b*r.
g,h=F(-C,A),F(-B,A)  # r²=g+h*r
class K:
    __slots__=('a','b')
    def __init__(self,a=0,b=0):
        if isinstance(a,K):
            self.a,self.b=a.a,a.b
        else:self.a,self.b=F(a),F(b)
    def __add__(self,b):
        b=K(b);return K(self.a+b.a,self.b+b.b)
    __radd__=__add__
    def __neg__(self):return K(-self.a,-self.b)
    def __sub__(self,b):return self+-K(b)
    def __rsub__(self,b):return K(b)+-self
    def __mul__(self,v):
        v=K(v);return K(self.a*v.a+self.b*v.b*g,self.a*v.b+self.b*v.a+self.b*v.b*h)
    __rmul__=__mul__
    def inv(self):
        a,b=self.a,self.b
        det=a*(a+h*b)-g*b*b
        assert det
        return K((a+h*b)/det,-b/det)
    def __truediv__(self,b):return self*K(b).inv()
    def __rtruediv__(self,b):return K(b)*self.inv()
    def __eq__(self,b):
        b=K(b);return self.a==b.a and self.b==b.b
    def sign(self):
        if not self.b:return (self.a>0)-(self.a<0)
        x=-self.a/self.b
        if x<=0:r_vs_x=1
        elif x>=1:r_vs_x=-1
        else:
            # polynomial strictly increasing on [0,1], zero at r;
            v=A*x*x+B*x+C
            assert v # r irrational
            r_vs_x=-((v>0)-(v<0))
        return (1 if self.b>0 else -1)*r_vs_x
    def __lt__(self,b):return (self-K(b)).sign()<0
    def __le__(self,b):return (self-K(b)).sign()<=0
    def __gt__(self,b):return (self-K(b)).sign()>0
    def __ge__(self,b):return (self-K(b)).sign()>=0
    def __abs__(self):return -self if self.sign()<0 else self
    def __repr__(self):return f'[{self.a},{self.b}]'
    def pair(self):return [str(self.a),str(self.b)]
r=K(0,1)
assert r*r*A+r*B+C==0
assert 0<r<1

# Rank-one updated unit-boundary voltage solution.
beta=r*Delta/(1+r*R)
p=[K(0) for _ in range(V)]
p[s]=K(1)
for a,ya,za in zip(nodes,y,z):p[a]=K(ya)-beta*za
assert all(0<=x<=1 for x in p)
alpha=abs(p[u]-p[v])
assert alpha==abs(K(Delta)/(1+r*R))
assert 0<alpha<K(F(1,Q))
assert C0+r*Delta*Delta/(1+r*R)==r

# All oriented edge flows including balancing external edge, Kirchhoff exact.
I=[(p[a]-p[b])*(r if e==special else 1) for e,(a,b) in enumerate(E[:-1])]+[-r]
div=[K(0) for _ in range(V)]
for (a,b),i in zip(E,I):div[a]+=i;div[b]-=i
assert all(i==0 for i in div)

# Plane rotation system -> left/right face labels.
out=[[] for _ in range(V)]
for e,((a,b),(aa,bb)) in enumerate(zip(E,angles)):
    out[a].append((aa,2*e));out[b].append((bb,2*e+1))
rot=[[d for angle,d in sorted(group)] for group in out]
nxt={}
for e,(a,b) in enumerate(E):
    for d,head in [(2*e,b),(2*e+1,a)]:
        rr=rot[head];j=rr.index(d^1)
        nxt[d]=rr[(j-1)%len(rr)]
face={}
nf=0
for d in range(2*len(E)):
    if d in face:continue
    z=d
    while z not in face:
        face[z]=nf;z=nxt[z]
    assert z==d
    nf+=1
assert V-len(E)+nf==2 # sphere, connected rotation
# Face stream potential with x[right]−x[left]=signed I.
adj=[[] for _ in range(nf)]
for e,i in enumerate(I):
    left,right=face[2*e],face[2*e+1]
    adj[left].append((right,i));adj[right].append((left,-i))
X={face[2*ref+1]:K(0)}
todo=deque(X)
while todo:
    f=todo.popleft()
    for ff,d in adj[f]:
        val=X[f]+d
        if ff in X:assert X[ff]==val
        else:X[ff]=val;todo.append(ff)
assert len(X)==nf and X[face[2*ref]]==r
tiles=[]
zero=[]
for e,(a,b) in enumerate(E[:-1]):
    x1,x2=sorted((X[face[2*e]],X[face[2*e+1]]))
    y1,y2=sorted((p[a],p[b]))
    if x1==x2:
        assert y1==y2;zero.append(e);continue
    assert 0<=x1<x2<=r and 0<=y1<y2<=1
    assert x2-x1==(y2-y1)*(r if e==special else 1)
    tiles.append((e,x1,x2,y1,y2))
# All exact positive-area tiles are inside outer rectangle and pairwise
# interior disjoint; exact area equality plus closed union gives coverage.
for i,(e,lx,hx,ly,hy) in enumerate(tiles):
    for f,LL,HH,BB,TT in tiles[:i]:
        assert min(hx,HH)<=max(lx,LL) or min(hy,TT)<=max(ly,BB), (e,f)
assert sum((hx-lx)*(hy-ly) for e,lx,hx,ly,hy in tiles)==r
hole=next(x for x in tiles if x[0]==special)
assert hole[4]-hole[3]==alpha
# Actually an interior hole, not even touching any outer side.
assert 0<hole[1]<hole[2]<r and 0<hole[3]<hole[4]<1
assert len(tiles)-1==n
# Save exact coordinates as pairs a+b*r for reproducibility.
data={'root_polynomial':[A,B,C],'root_interval':['0','1'],'n_squares':n,
      'alpha_pair':alpha.pair(),'tile_coordinates':[{'edge':e,'type':'rectangle' if e==special else 'square',
      'x_min':lx.pair(),'x_max':hx.pair(),'y_min':ly.pair(),'y_max':hy.pair()} for e,lx,hx,ly,hy in tiles]}
Path(__file__).with_name('K023_interior_counterexample_coordinates.json').write_text(json.dumps(data,indent=2)+'\n')
print('PASS all unit-network rational equations; Delta',Delta,'C0',C0,'R',R)
print('PASS exact fixed-point polynomial',A,B,C,'discriminant',disc,'non-square')
print('PASS 13^53 < denominator * 8^53; phi<13/8; alpha<phi^-53')
print('PASS connected planar rotation genus 0; exact face stream, Kirchhoff and voltage')
print('PASS all',len(tiles)-1,'positive square tiles + one strictly interior rectangle; zero edges',zero)
print('PASS all pairwise interior-disjoint and exact total area; special aspect r and positive alpha')
print('Exact hole coordinates a+b*r:',[x.pair() for x in hole[1:]])
