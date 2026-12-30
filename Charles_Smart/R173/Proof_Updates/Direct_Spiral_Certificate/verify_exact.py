#!/usr/bin/env python3
"""Exact integer interval certificate for the R173 spiral comparison counterexample.
No floating-point arithmetic enters certificate decisions. All interval endpoints are rational.
"""
import json,sys,time
from pathlib import Path
from fractions import Fraction as F
from math import comb,factorial
S=10**50

def ceildiv(a,b): return -((-a)//b)
class I:
 __slots__=('l','u')
 def __init__(self,l,u):self.l=l;self.u=u
 @staticmethod
 def q(x):
  if isinstance(x,I):return x
  if not isinstance(x,F):x=F(x)
  return I((x.numerator*S)//x.denominator,ceildiv(x.numerator*S,x.denominator))
 def __neg__(a):return I(-a.u,-a.l)
 def __add__(a,b):
  b=I.q(b);return I(a.l+b.l,a.u+b.u)
 __radd__=__add__
 def __sub__(a,b):return a+-I.q(b)
 def __rsub__(a,b):return I.q(b)+-a
 def __mul__(a,b):
  b=I.q(b);v=[a.l*b.l,a.l*b.u,a.u*b.l,a.u*b.u];return I(min(v)//S,ceildiv(max(v),S))
 __rmul__=__mul__
 def __truediv__(a,b):
  b=I.q(b)
  assert b.l>0 or b.u<0
  if b.u<0:return (-a)/(-b)
  v=[(x*S,y) for x in [a.l,a.u] for y in [b.l,b.u]]
  return I(min(x//y for x,y in v),max(ceildiv(x,y) for x,y in v))
 def sq(a):
  lo=0 if a.l<=0<=a.u else min(a.l*a.l,a.u*a.u)
  return I(lo//S,ceildiv(max(a.l*a.l,a.u*a.u),S))
 def pow(a,n):
  if n==0:return I.q(1)
  if n==1:return a
  v=a.pow(n//2).sq();return v*a if n%2 else v
 def mid(a,b):return I((a.l+b.l)//2,ceildiv(a.u+b.u,2))
 def hull(a):return a
 def __repr__(a):return f'[{a.l}/{S},{a.u}/{S}]'

def arctan_bounds(d,n=65):
 v=sum((F((-1)**j,(2*j+1)*d**(2*j+1)) for j in range(n)),F(0))
 r=F((-1)**n,(2*n+1)*d**(2*n+1));return min(v,v+r),max(v,v+r)
a,b=arctan_bounds(5);c,d=arctan_bounds(239);PI=I(I.q(16*a-4*d).l,I.q(16*b-4*c).u)
assert PI.l>3*S and PI.u<4*S
PI2=2*PI
# Taylor degree 64/65, |x|<4, remainder <1 fixed-point unit
assert F(4**66,factorial(66))<F(1,S)
assert F(4**67,factorial(67))<F(1,S)

def trig_point(t):
 x=PI*I(t,t);x2=x.sq();co=term=I.q(1);si=term2=x
 for j in range(1,33):
  term=-(term*x2)/((2*j-1)*(2*j));co=co+term
  term2=-(term2*x2)/((2*j)*(2*j+1));si=si+term2
 return I(co.l-1,co.u+1),I(si.l-1,si.u+1)

def trig_range(t0,t1):
 tm=(t0+t1)//2;co,si=trig_point(tm);rad=ceildiv(PI.u*max(tm-t0,t1-tm),S)
 return I(max(-S,co.l-rad),min(S,co.u+rad)),I(max(-S,si.l-rad),min(S,si.u+rad))

def split(b):
 layers=[b]
 while len(layers[-1])>1:
  x=layers[-1];layers.append([I.mid(x[i],x[i+1]) for i in range(len(x)-1)])
 return [x[0] for x in layers],[x[-1] for x in reversed(layers)]
def ihull(b):return I(min(x.l for x in b),max(x.u for x in b))

path=sys.argv[1] if len(sys.argv)>1 else str(Path(__file__).with_name('certificate.json'))
z=json.load(open(path));ki,ci,mi,N,ampi=z['params'];k,c,m,amp=[I.q(F(v,1000)) for v in (ki,ci,mi,ampi)];assert F(ki,1000)>2 and mi>ki
C=I.q(F(4**N,comb(2*N,N)))
D,E=z['denoms'];knots=z['knots'];mean=F(*z['mean']);assert S%D==0
assert knots[0][0]==0 and knots[-1][0]==D and knots[0][1:]==knots[-1][1:]
calc=F(0)
for (t0,y0,d0),(t1,y1,d1) in zip(knots,knots[1:]):
 assert t0<t1
 h=F(t1-t0,D);calc+=h*F(y0+y1,2*E)+h*h*F(d0-d1,12*E)
assert calc==mean

# Optional explicit perturbation size bounds, verified on all Hermite controls.
assert F(4**N,comb(2*N,N))<32
for (t0,y0,d0),(t1,y1,d1) in zip(knots,knots[1:]):
 h=F(t1-t0,D);b0=F(y0,E)-mean;b3=F(y1,E)-mean
 bs=[b0,b0+h*F(d0,3*E),b3-h*F(d1,3*E),b3]
 assert max(map(abs,bs))<100000
 # d/ds = (d/dt)/(2*pi), and 2*pi>6.
 assert max(abs(3*(bs[j+1]-bs[j])/h) for j in range(3))<6*10**10
print('PROFILE_BOUNDS PASS |p|<100000, |p_prime|<10^10, C<32',flush=True)

# Exact simplified Riccati identity, with S0=1+c² and X=S0*h'/k-c.
# Multiply Lq/q by positive denom k*S0*(1+X²)².
S0=1+c.sq()
def residual(t0,t1,p,ps):
 co,si=trig_range(t0,t1)
 co2=co.sq();hp=amp*(1-C*co2.pow(N));hpp=amp*C*N*co2.pow(N-1)*co*si
 X=S0*hp/k-c;X2=X.sq();W=1+X2
 denom=k*S0*W.sq()
 val=k*S0.sq()*X2*W*ps+2*S0.pow(3)*X*hpp*(p-m*hp/k)+denom*(c*p-m)+k*W*(S0*X*p+m*(1-c*X)).sq()
 return val,denom

# Source signs at two exact phases, from the base directional curvature formula.
def base_curvature(t):
 co,si=trig_range(t,t);co2=co.sq()
 hp=amp*(1-C*co2.pow(N));hpp=amp*C*N*co2.pow(N-1)*co*si
 X=S0*hp/k-c;X2=X.sq()
 return k*(k-1)+S0*hp.sq()-c*(2*k-1)*hp+S0*X2*hpp/(1+X2)
Dpos=base_curvature(0);Dneg=base_curvature(97*S//100)
assert Dpos.l>0 and Dneg.u<0
print('SOURCE_SIGNS PASS',Dpos,Dneg,flush=True)

# Demand actual Lq/q < -1/2 for each accepted interval, by proving N+den^2/2<0.
count=0;maxdepth=0;best=-(10**100);start=time.time();lastcount=0
loidx=int(sys.argv[2]) if len(sys.argv)>2 else 0;hiidx=int(sys.argv[3]) if len(sys.argv)>3 else len(knots)-1
for i in range(loidx,hiidx):
 (t0,y0,d0),(t1,y1,d1)=knots[i:i+2];h=F(t1-t0,D)
 b0=F(y0,E)-mean;b3=F(y1,E)-mean;b1=b0+h*F(d0,3*E);b2=b3-h*F(d1,3*E)
 bern=[b0,b1,b2,b3];bp=[I.q(3*(bern[j+1]-bern[j])/h)/PI2 for j in range(3)]
 stack=[(t0*(S//D),t1*(S//D),[I.q(x) for x in bern],bp,0)]
 while stack:
  x0,x1,b,pd,dep=stack.pop();assert x0<x1
  val,den=residual(x0,x1,ihull(b),ihull(pd));test=val+den/2
  if test.u<0 and den.l>0:
   count+=1;maxdepth=max(maxdepth,dep);best=max(best,test.u);continue
  if dep>=32:
   print('FAILED',i,dep,x0,x1,test,den,flush=True);sys.exit(1)
  mid=(x0+x1)//2
  # exact dyadic split; all original coordinates multiples of 2^36 at scale S
  assert (x0+x1)%2==0
  bb,bc=split(b);dd,de=split(pd);stack.append((mid,x1,bc,de,dep+1));stack.append((x0,mid,bb,dd,dep+1))
 if i%1000==0:print('verified knots',i,'of',hiidx,'leaves',count,'maxdepth',maxdepth,'elapsed seconds',int(time.time()-start),flush=True)
print('PASS',loidx,hiidx,'leaves',count,'maxdepth',maxdepth,'max upper numerator',best,'scale',S,flush=True)
