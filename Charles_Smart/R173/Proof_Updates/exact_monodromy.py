#!/usr/bin/env python3
"""Exact rational interval certificate for two-state spiral monodromy.
All arithmetic is Fraction with outward dyadic rounding; no float is used
except display after the assertions. See AUDIT.md for the mathematical proof.
"""
from fractions import Fraction as F
from math import isqrt
GRID=2**112
def floorf(x): return x.numerator//x.denominator
def down(x): return F(floorf(x*GRID),GRID)
def up(x): return -down(-x)
class I:
 def __init__(self,a,b=None):
  if isinstance(a,I):
   assert b is None;self.lo,self.hi=a.lo,a.hi;return
  self.lo,self.hi=down(F(a)),up(F(a if b is None else b))
  assert self.lo<=self.hi
 def __add__(self,o):
  o=I(o);return I(self.lo+o.lo,self.hi+o.hi)
 __radd__=__add__
 def __neg__(self):return I(-self.hi,-self.lo)
 def __sub__(self,o):return self+(-I(o))
 def __rsub__(self,o):return I(o)+(-self)
 def __mul__(self,o):
  o=I(o);p=[a*b for a in (self.lo,self.hi) for b in (o.lo,o.hi)];return I(min(p),max(p))
 __rmul__=__mul__
 def inv(self):
  assert self.lo*self.hi>0,(self.lo,self.hi)
  return I(1/self.hi,1/self.lo)
 def __truediv__(self,o):return self*I(o).inv()
 def __rtruediv__(self,o):return I(o)*self.inv()
 def sq(self):
  return I(0 if self.lo<=0<=self.hi else min(self.lo*self.lo,self.hi*self.hi),max(self.lo*self.lo,self.hi*self.hi))
 def sqrt(self):
  assert self.lo>=0
  a=isqrt(floorf(self.lo*GRID*GRID));b=isqrt(floorf(self.hi*GRID*GRID))+1
  return I(F(a,GRID),F(b,GRID))
 def show(self):return (float(self.lo),float(self.hi))

# Alternating Taylor sums with next-term remainder, exact rational.
def atan_small(x,n=80):
 x=F(x); assert 0<x<1
 terms=[(-1)**j*x**(2*j+1)/F(2*j+1) for j in range(n)]
 a=sum(terms,F(0));b=a+(-1)**n*x**(2*n+1)/F(2*n+1)
 return I(min(a,b),max(a,b))
PI=16*atan_small(F(1,5))-4*atan_small(F(1,239))
assert PI.lo>F(31415926535,10**10) and PI.hi<F(31415926536,10**10)

# Positive exponential series, tail <= twice next term for x<=2.
def exp_pos(x):
 x=F(x);assert 0<=x<=2
 a=F(1);t=F(1)
 for j in range(1,51):
  t=t*x/j;a+=t
 return I(a,a+2*t*x/51)
def exp_small(x):
 x=F(x)
 return exp_pos(x) if x>=0 else exp_pos(-x).inv()
def exp_iv(x):
 x=I(x)
 if x.hi<=-100:
  # e>2 from its defining series; so e^(-100)<2^-100.
  return I(0,F(1,2**100))
 assert -2<=x.lo<=x.hi<=2,x.show()
 return I(exp_small(x.lo).lo,exp_small(x.hi).hi)

# All trig arguments lie in [0,1]; alternating Taylor next term bounds.
def trig_small(x,cos=False,n=40):
 x=F(x);assert 0<=x<=1
 t=F(1) if cos else x;a=t
 for j in range(1,n):
  j0=2*j if cos else 2*j+1
  t=-t*x*x/(j0*(j0-1));a+=t
 j0=2*n if cos else 2*n+1
 b=a-t*x*x/(j0*(j0-1))
 return I(min(a,b),max(a,b))
def sin_iv(x):
 x=I(x)
 assert 0<=x.lo<=x.hi<=1
 return I(trig_small(x.lo).lo,trig_small(x.hi).hi)
def cos_iv(x):
 x=I(x);assert 0<=x.lo<=x.hi<=1
 return I(trig_small(x.hi,True).lo,trig_small(x.lo,True).hi)

c,m,S=I(4),I(3),I(17)
x1,x2=I(F(-1,10)),I(-100)
atan1=-atan_small(F(1,10));atan2=-PI/2+atan_small(F(1,100))
t2=2*PI*(-c-x1)/(x2-x1);t1=2*PI-t2
assert t1.lo>6 and t1.hi<F(61,10)
assert t2.lo>F(24,100) and t2.hi<F(25,100)

def mat(x,at,lam):
 A=S*x.sq()/(1+x.sq())
 z=m/S*(c+((1+x.sq())*at-x)/x.sq())
 B=c+2*m*x*(1-c*x)/(1+x.sq())
 C=m.sq()*(1-c*x).sq()/(S*(1+x.sq()))
 return [[z,1/A],[m-lam-C-(B+A*z)*z,-(B+A*z)/A]]
Id=[[I(1),I(0)],[I(0),I(1)]]
def add(X,Y): return [[X[i][j]+Y[i][j] for j in range(2)]for i in range(2)]
def sub(X,Y): return [[X[i][j]-Y[i][j] for j in range(2)]for i in range(2)]
def mul(X,Y):return [[sum((X[i][k]*Y[k][j]for k in range(2)),I(0)) for j in range(2)]for i in range(2)]
def scale(a,X):return [[a*X[i][j] for j in range(2)]for i in range(2)]
def trace(X):return X[0][0]+X[1][1]
def det(X):return X[0][0]*X[1][1]-X[0][1]*X[1][0]

def exp_real(X,t):
 a=trace(X)/2;disc=a.sq()-det(X);assert disc.lo>0
 root=disc.sqrt();rp=a+root;rm=a-root
 assert (rm*t).hi<=-100
 ep=exp_iv(rp*t);em=exp_iv(rm*t)
 return scale(1/(2*root),add(scale(ep,sub(X,scale(rm,Id))),scale(em,sub(scale(rp,Id),X))))
def exp_complex(X,t):
 a=trace(X)/2;disc=det(X)-a.sq();assert disc.lo>0
 w=disc.sqrt();angle=w*t;assert angle.hi<1
 return scale(exp_iv(a*t),add(scale(cos_iv(angle),Id),scale(sin_iv(angle)/w,sub(X,scale(a,Id)))))
def data(lam):
 X1=mat(x1,atan1,lam);X2=mat(x2,atan2,lam)
 T1=exp_real(X1,t1);T2=exp_complex(X2,t2)
 M=mul(T2,T1)
 de=exp_iv(t1*trace(X1)+t2*trace(X2))
 return X1,X2,T1,T2,M,de

for lam,positive in [(F(19,10),True),(F(39,20),False)]:
 *_,M,de=data(I(lam))
 signal=trace(M)-1-de
 assert signal.lo>F(6,100) if positive else signal.hi<F(-3,100)
 print('lambda',lam,'trace−1−det',signal.show())

# Certify the endpoint positivity conditions uniformly over the full λ bracket.
# Splitting only parameter λ; NO phase interpolation or ODE numerical integration.
mi_b=F(10);mi_q=F(10);ma_angle=F(0)
for i in range(100):
 lo=F(19,10)+F(i,2000);hi=lo+F(1,2000)
 X1,X2,T1,T2,M,de=data(I(lo,hi))
 B=M[0][1];assert B.lo>F(1,3)
 j=(1-M[0][0])/B
 qmid=T1[0][0]+T1[0][1]*j
 assert qmid.lo>F(4,5)
 angle=(det(X2)-(trace(X2)/2).sq()).sqrt()*t2
 assert angle.hi<F(1,10)
 mi_b=min(mi_b,B.lo);mi_q=min(mi_q,qmid.lo);ma_angle=max(ma_angle,angle.hi)
print('full bracket: M01 >',float(mi_b),'q(mid) >',float(mi_q),'ω*t2 <',float(ma_angle))
print('ALL EXACT RATIONAL INTERVAL CHECKS PASSED')
