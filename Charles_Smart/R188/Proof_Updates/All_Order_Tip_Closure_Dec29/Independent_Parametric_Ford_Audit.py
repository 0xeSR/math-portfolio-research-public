import json,sympy as s
from fractions import Fraction as F
from pathlib import Path
b=s.symbols('b',integer=True,positive=True)
t=s.symbols('t',integer=True,nonnegative=True)
D=json.loads((Path(__file__).parent/'ford_unbounded'/'ford_symbolic_choices.json').read_text())
def expr(z):
 a,c=map(F,z);return s.Rational(a.numerator,a.denominator)*b+s.Rational(c.numerator,c.denominator)
def add(x,y):return tuple(s.expand(a+c)for a,c in zip(x,y))
def sub(x,y):return tuple(s.expand(a-c)for a,c in zip(x,y))
def sm(k,x):return tuple(s.expand(k*a)for a in x)
def J(x):return (-x[1],x[0])
def cross(x,y):return s.expand(x[0]*y[1]-x[1]*y[0])
def pospoly(p,strict=False):
 p=s.Poly(s.expand(p.subs(b,t+12)),t)
 ok=all(v>=0 for v in p.all_coeffs()) and (not strict or p.eval(0)>0)
 return ok,tuple(map(str,p.all_coeffs()))
def sign_fixed(p):
 if pospoly(p)[0]:return 1
 if pospoly(-p)[0]:return -1
 raise AssertionError(('nonconstant sign',p))
def require_nonneg(p):
 z=pospoly(p);assert z[0],p
 return z[1]
def require_pos(p):
 z=pospoly(p,True);assert z[0],p
 return z[1]
PL=[(expr(q),tuple(map(expr,h)),tuple(S))for q,h,S in D['PL']]
AL=[(expr(q),tuple(map(expr,h)),tuple(S))for q,h,S in D['AL']]
V=[tuple(map(expr,x))for x in D['legs']]
c=76*b*b+92*b+28
assert all(s.expand(cross(V[i],V[(i+1)%3])-c)==0 for i in range(3))
# Verify parity after b=12T, every affine quantity must have correct integer coefficients.
def integral_parity(z):
 p=s.Poly(s.expand(z.subs(b,12*t)),t)
 assert all(x.is_Integer for x in p.all_coeffs()),p
 assert p.coeff_monomial(t)%2==0,p
 return int(p.eval(0)%2)
Ppar={(integral_parity(h[0]+q),integral_parity(h[1]+q))for q,h,S in PL}
Apar={(integral_parity(h[0]+q),integral_parity(h[1]+q))for q,h,S in AL}
assert len(Ppar)==1 and Apar=={(0,0)}
print('parity standard',Ppar,'actual',Apar,'#leaves',len(PL),len(AL))

# Explicit rectangular test, no assumptions about slope signs.
def inside(R,x):
 q,h,_=R;d=sub(x,h)
 return all(pospoly(q+e)[0] and pospoly(q-e)[0]for e in d)
def value_edge(R,x,y):
 q,h,S=R
 X=sum(sub(x,h));Y=sum(sub(y,h))
 return s.expand(S[0]*(y[0]-x[0])+S[1]*(y[1]-x[1])+sign_fixed(X)*X-sign_fixed(Y)*Y)
def support(a,b):
 val=F(0);p=3
 while a and b:
  val+=F(min(a,b),p)
  if a<=b:b-=a
  else:a-=b
  p*=3
 return s.Rational(val.numerator,val.denominator)
for i,(off,H,W) in enumerate(D['choices'],1):
 X=tuple(map(expr,off));assert all(integral_parity(z)==0 for z in X)
 rho=(2*(b+1)/3,0);y=add(X,rho);k,A,B=map(int,W[:3]);u=cross(y,V[(k+1)%3]);v=cross(V[k],y)
 K=support(A,B);margin=2*c*K/3-A*u-B*v
 sector=(require_nonneg(u),require_nonneg(v));marg=require_pos(margin)
 assert s.simplify(margin-s.sympify(W[3],locals={'b':b}))==0
 # Check every witness lies in periodic neighbor ±2, strict normalized shift bound.
 shifts=[require_pos(2*c+sgn*det)for det in (cross(X,V[1]),cross(V[0],X))for sgn in (-1,1)]
 # Actual neighborhood square-center ownership and edge restrictions.
 owners=[next(j for j,R in enumerate(AL) if inside(R,add(X,d)))for d in ((-1,-1),(-1,1),(1,-1),(1,1))]
 edge_ids=[];edge_values=[]
 for d in ((2,0),(-2,0),(0,2),(0,-2)):
  Y=add(X,d)
  j=next(j for j,R in enumerate(AL)if inside(R,X) and inside(R,Y))
  edge_ids.append(j);edge_values.append(value_edge(AL[j],X,Y))
 assert sum(edge_values)==4*(H-1)
 print(i,'offset',X,'height',H,'sector polynomials b>=12',sector,'strict margin shifted',marg,'neighbor bounds shifted',shifts)
 print('  squares',owners,'edge leaves',edge_ids,'four-times increments',edge_values)
print('PASS exact margins, parity, all six actual heights and ±2 neighbor coverage')
X0=tuple(map(expr,D['choices'][0][0]))
for i,(off,H,W) in enumerate(D['choices'],1):
 X=sub(tuple(map(expr,off)),X0)
 bounds=[require_pos(2*c+sgn*det)for det in (cross(X,V[1]),cross(V[0],X))for sgn in (-1,1)]
 print('reanchored ±2',i,bounds)
print('PASS reanchored differences')
