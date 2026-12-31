"""Exact parametric certificate of two self-map macros on J=[4/5,5/6]."""
from fractions import Fraction as F
from collections import deque
from pathlib import Path
import json
L=10
LO,HI=F(4,5),F(5,6)
rate=F(19,50)
assert rate>0 and 2*rate*rate-6*rate+2>0 # rate²−3rate+1>0, rate<1; equivalently below smaller root
class Lin:
    # numerator a+b*r over common positive denominator 1+R*r
    __slots__=('a','b')
    def __init__(self,a=0,b=0): self.a,self.b=F(a),F(b)
    def __add__(self,v):
        if not isinstance(v,Lin):assert v==0; return self
        return Lin(self.a+v.a,self.b+v.b)
    __radd__=__add__
    def __neg__(self):return Lin(-self.a,-self.b)
    def __sub__(self,v):return self+-v
    def __mul__(self,v):
        if isinstance(v,Lin):return (self.a*v.a,self.a*v.b+self.b*v.a,self.b*v.b)
        return Lin(self.a*v,self.b*v)
    def val(self,r):return self.a+self.b*r
    def ge(self,v):return all((self-v).val(r)>=0 for r in (LO,HI))
    def gt(self,v):return all((self-v).val(r)>0 for r in (LO,HI))
    def __eq__(self,v):
        if not isinstance(v,Lin):return v==0 and self.a==0 and self.b==0
        return self.a==v.a and self.b==v.b
    def pair(self):return [str(self.a),str(self.b)]
def ordered(a,b):
    if a.ge(b):return b,a
    assert b.ge(a);return a,b
def make(multiplicity):
    nv=3*(L+1);idx=lambda i,j:3*i+j
    s,t=idx(0,0),idx(0,2);u,v=idx(0,1),idx(1,1)
    E=[];angles=[]
    def edge(a,b,aa,bb):E.append((a,b));angles.append((aa,bb))
    for i in range(L):
        for j in range(3):edge(idx(i,j),idx(i+1,j),0,180)
    for i in range(L+1):
        for j in range(2):edge(idx(i,j),idx(i,j+1),270,90)
    for ii in range(multiplicity):edge(idx(L,0),idx(L,1),275+5*ii,85-5*ii)
    n=len(E);assert n==52+multiplicity
    unit_edges=E[:]
    edge(u,v,5,175);special=n
    edge(s,t,225,135);ref=n+1
    Lap=[[0]*nv for _ in range(nv)]
    for a,b in unit_edges:
        Lap[a][a]+=1;Lap[b][b]+=1;Lap[a][b]-=1;Lap[b][a]-=1
    nodes=[i for i in range(nv) if i not in (s,t)];ix={a:j for j,a in enumerate(nodes)}
    D=[[F(Lap[a][b]) for b in nodes] for a in nodes]
    c=[F(-Lap[a][s]) for a in nodes]
    q=[F(int(a==u)-int(a==v)) for a in nodes]
    M=[row[:]+[ca,qa] for row,ca,qa in zip(D,c,q)]
    for i in range(nv-2):
        j=next(j for j in range(i,nv-2) if M[j][i])
        M[i],M[j]=M[j],M[i];p0=M[i][i];M[i]=[a/p0 for a in M[i]]
        for j in range(nv-2):
            if j!=i and M[j][i]:
                p0=M[j][i];M[j]=[a-p0*b for a,b in zip(M[j],M[i])]
    y=[row[-2] for row in M];z=[row[-1] for row in M]
    assert all(sum(a*b for a,b in zip(row,y))==b for row,b in zip(D,c))
    assert all(sum(a*b for a,b in zip(row,z))==b for row,b in zip(D,q))
    Delta=y[ix[u]]-y[ix[v]];R=z[ix[u]]-z[ix[v]]
    C0=F(Lap[s][s])+sum(F(Lap[s][a])*y[ix[a]] for a in nodes)
    assert R>0 and Delta!=0
    # actual potential numerator relative to common denominator den
    zero,den=Lin(0),Lin(1,R)
    p=[zero for _ in range(nv)];p[s]=den
    for a,ya,za in zip(nodes,y,z):p[a]=Lin(ya,ya*R-Delta*za)
    assert all(x.ge(zero) and den.ge(x) for x in p)
    assert p[u]-p[v]==Lin(Delta,0)
    W=Lin(C0,C0*R+Delta*Delta) # outer width numerator; F(r)=W/den
    I=[p[a]-p[b] for a,b in unit_edges]+[Lin(0,Delta),-W]
    div=[zero for _ in range(nv)]
    for (a,b),i in zip(E,I):div[a]+=i;div[b]-=i
    assert all(i==0 for i in div)
    out=[[] for _ in range(nv)]
    for e,((a,b),(aa,bb)) in enumerate(zip(E,angles)):
        out[a].append((aa,2*e));out[b].append((bb,2*e+1))
    rot=[[d for angle,d in sorted(group)] for group in out]
    nxt={}
    for e,(a,b) in enumerate(E):
        for d,head in [(2*e,b),(2*e+1,a)]:
            rr=rot[head];j=rr.index(d^1);nxt[d]=rr[(j-1)%len(rr)]
    face={};nf=0
    for d in range(2*len(E)):
        if d in face:continue
        zz=d
        while zz not in face:face[zz]=nf;zz=nxt[zz]
        assert zz==d;nf+=1
    assert nv-len(E)+nf==2
    adj=[[] for _ in range(nf)]
    for e,i in enumerate(I):
        left,right=face[2*e],face[2*e+1]
        adj[left].append((right,i));adj[right].append((left,-i))
    X={face[2*ref+1]:zero};todo=deque(X)
    while todo:
        f=todo.popleft()
        for ff,d in adj[f]:
            val=X[f]+d
            if ff in X:assert X[ff]==val
            else:X[ff]=val;todo.append(ff)
    assert len(X)==nf and X[face[2*ref]]==W
    tiles=[]
    for e,(a,b) in enumerate(E[:-1]):
        lx,hx=ordered(X[face[2*e]],X[face[2*e+1]])
        ly,hy=ordered(p[a],p[b])
        assert lx.ge(zero) and hx.gt(lx) and W.ge(hx)
        assert ly.ge(zero) and hy.gt(ly) and den.ge(hy)
        if e==special:
            assert hy-ly==Lin(abs(Delta))
            assert hx-lx==Lin(0,abs(Delta))
        else:assert hx-lx==hy-ly
        tiles.append((e,lx,hx,ly,hy))
    area=[F(0)]*3
    for i,(e,lx,hx,ly,hy) in enumerate(tiles):
        for f,LL,HH,BB,TT in tiles[:i]:
            assert LL.ge(hx) or lx.ge(HH) or BB.ge(hy) or ly.ge(TT),(e,f)
        for j,c0 in enumerate((hx-lx)*(hy-ly)):area[j]+=c0
    assert tuple(area)==W*den
    hole=tiles[-1]
    assert hole[0]==special and hole[1].gt(zero) and W.gt(hole[2]) and hole[3].gt(zero) and den.gt(hole[4])
    fw=lambda x:W.val(x)/den.val(x)
    fl,fh=fw(LO),fw(HI)
    assert LO<fl<fh<HI
    maxalpha=abs(Delta)/(1+LO*R)
    # Area of inner versus outer not alpha² unless equal aspect. Outer
    # dims F(r) x 1, inner dims r*alpha x alpha, ratio r/F(r)*alpha².
    # In infinite composition aspect ratios telescope; alternatively bound
    # r/F(r) <= HI/LO per macro.
    assert maxalpha**2*HI/LO < rate**n
    print('PASS macro',multiplicity,'n',n,'C0',C0,'Delta',Delta,'R',R)
    print('  exact positive tiling, all pairwise disjoint and area identity for every r∈J')
    print('  strict interior hole and exact contraction factor < (19/50)^n in area')
    print('  F(J)=',fl,fh,'strictly inside J')
    return fl,fh, {'multiplicity':multiplicity,'n':n,'C0':str(C0),'R':str(R),'Delta':str(Delta),
      'width_numerator':W.pair(),'denominator':den.pair(),
      'tile_coordinates_numerators':[{'edge':e,'type':'rectangle' if e==special else 'square',
      'x_min':lx.pair(),'x_max':hx.pair(),'y_min':ly.pair(),'y_max':hy.pair()} for e,lx,hx,ly,hy in tiles]}
l1,h1,m1=make(1);l2,h2,m2=make(2)
assert h1<l2
print('PASS both image intervals disjoint exactly')
# Integer Mobius matrices, both with determinant much smaller than their constant denominator
for data, (a,b,c,d),det in [(m1,(201254839198,117246177809,248764662247,144924245989),1),(m2,(284448170107,165712590379,351597274386,204832026470),4)]:
    assert [F(a,c),F(b,c)] == [F(x) for x in data['width_numerator']]
    assert [F(1),F(d,c)] == [F(x) for x in data['denominator']]
    assert b*c-a*d==det and c>det
print('PASS rational denominators strictly increase under both forward maps; all infinite-coded inputs irrational')
Path(__file__).with_name('K023_interior_cantor_parametric_coordinates.json').write_text(json.dumps({'J':[str(LO),str(HI)], 'rate':str(rate),'macros':[m1,m2]},indent=2)+'\n')
