#!/usr/bin/env python3
"""Independent interval check of the spiral Riccati candidate.
Each elementary binary64 arithmetic result is expanded one representable
number outward. Trigonometric functions use explicit Taylor remainder,
not libc trig. Integer data and the rational mean are enclosed on conversion.
All intervals must satisfy strict negativity; failed cells are subdivided.
"""
import json,math,sys
from pathlib import Path
from fractions import Fraction
import numpy as np
np.seterr(over='raise',divide='raise',invalid='raise',under='ignore')
lo=lambda x:np.nextafter(x,-np.inf)
hi=lambda x:np.nextafter(x,np.inf)
class I:
 __slots__=('l','h')
 def __init__(self,l,h=None):
  self.l=np.asarray(l,dtype=np.float64);self.h=self.l if h is None else np.asarray(h,dtype=np.float64)
 def __add__(a,b):
  b=asI(b);return I(lo(a.l+b.l),hi(a.h+b.h))
 __radd__=__add__
 def __neg__(a):return I(-a.h,-a.l)
 def __sub__(a,b):return a+-asI(b)
 def __rsub__(a,b):return asI(b)+-a
 def __mul__(a,b):
  b=asI(b);v=[a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h]
  return I(lo(np.minimum.reduce(v)),hi(np.maximum.reduce(v)))
 __rmul__=__mul__
 def __truediv__(a,b):
  b=asI(b);assert np.all((b.l>0)|(b.h<0))
  return a*I(lo(1/b.h),hi(1/b.l))
 def __rtruediv__(a,b):return asI(b)/a
 def sq(a):
  x=a.l*a.l;y=a.h*a.h
  return I(np.where((a.l<=0)&(a.h>=0),0,np.maximum(0,lo(np.minimum(x,y)))),hi(np.maximum(x,y)))
 def pow(a,n):
  if n==0:return I(1)
  if n==1:return a
  x=a.sq().pow(n//2)
  return x*a if n%2 else x
def asI(x):return x if isinstance(x,I) else I(x)
def q(n,d=1):
 x=float(Fraction(int(n),int(d)));return I(lo(x),hi(x))
def qa(a,d):
 x=np.asarray(a,dtype=np.float64);return I(lo(x),hi(x))/q(d)
def atan_bounds(k,n):
 x=Fraction(1,k);s=sum(((-1)**j*x**(2*j+1)/Fraction(2*j+1)) for j in range(n))
 t=((-1)**n*x**(2*n+1)/Fraction(2*n+1))
 return min(s,s+t),max(s,s+t)
a,b=atan_bounds(5,28);c,d=atan_bounds(239,12)
pilo=16*a-4*d;pihi=16*b-4*c
pi=I(lo(float(pilo)),hi(float(pihi)))
# For |theta|<=4, cosine degree 40 and sine degree 41:
# Lagrange absolute remainders <=4^41/41!,4^42/42!.
def trig(x):
 mid=(x.l+x.h)*0.5
 assert np.all(np.abs(mid)<=4)
 delta=hi(np.maximum(np.abs(mid-x.l),np.abs(x.h-mid)))
 z=I(mid);z2=z.sq()
 c=q(1,math.factorial(40))
 for k in range(19,-1,-1):c=c*z2+q((-1)**k,math.factorial(2*k))
 s=q(1,math.factorial(41)) # sign at k=20 positive
 for k in range(19,-1,-1):s=s*z2+q((-1)**k,math.factorial(2*k+1))
 s=s*z
 cr=hi(delta+q(4**41,math.factorial(41)).h)
 sr=hi(delta+q(4**42,math.factorial(42)).h)
 return I(np.maximum(-1,lo(c.l-cr)),np.minimum(1,hi(c.h+cr))),I(np.maximum(-1,lo(s.l-sr)),np.minimum(1,hi(s.h+sr)))

data=json.load(open(sys.argv[1] if len(sys.argv)>1 else str(Path(__file__).with_name('certificate.json'))))
ks,cs,ms,K,aa=map(int,data['params']);D,E=map(int,data['denoms']);a=np.array(data['knots'],dtype=np.int64)
assert a[0,0]==0 and a[-1,0]==D and np.all(np.diff(a[:,0])>0)
assert np.array_equal(a[0,1:],a[-1,1:])
mu=Fraction(*data['mean']);actual=Fraction(0)
for (t,y,j),(t1,y1,j1) in zip(a[:-1],a[1:]):
 h=Fraction(int(t1)-int(t),D)
 actual+=h*Fraction(int(y)+int(y1),2*E)+h*h*Fraction(int(j)-int(j1),12*E)
assert actual==mu
k,c,m,amp=q(ks,1000),q(cs,1000),q(ms,1000),q(aa,1000)
C=q(4**K,math.comb(2*K,K));mean=q(mu.numerator,mu.denominator)
def check(i,wlo,whi):
 t0=qa(a[i,0],D);h=qa(a[i+1,0]-a[i,0],D)
 w=I(wlo,whi)
 # Hermite cubic in normalized local coordinate
 y0=qa(a[i,1],E)-mean;y1=qa(a[i+1,1],E)-mean
 d0=qa(a[i,2],E)*h;d1=qa(a[i+1,2],E)*h
 A=2*y0-2*y1+d0+d1;B=-3*y0+3*y1-2*d0-d1
 pp=y0+w*(d0+w*(B+w*A))
 pd=(d0+w*(2*B+w*3*A))/h/(2*pi)
 # Exact h'=amp*(1-C cos^(2K)(s/2)), with h''=d/ds.
 co,si=trig(pi*(t0+h*w))
 hp=amp*(1-C*co.pow(2*K));hpp=amp*C*K*co.pow(2*K-1)*si
 pp2=hp.sq()+hpp
 P=k-c*hp;Q=hp;R=k*(k-1)-c*(2*k-1)*hp+c.sq()*pp2
 S=(k-1)*hp-c*pp2;TT=P+pp2
 den=P.sq()+Q.sq()
 # exact lower bound ||(k-cp,p)||²>=k²/(1+c²), avoids broad-den interval
 den=I(np.maximum(den.l,(k.sq()/(1+c.sq())).l),den.h)
 f=(P.sq()*R+2*P*Q*S+Q.sq()*TT)/den
 da=(2*m*(P*R+Q*S-f*P)+m*(m-1)*P.sq()+m*Q.sq())/den
 dp=(2*(-c*(P*R+Q*S-f*P)+(P*S+Q*TT-f*Q))-c*(2*m-1)*P.sq()+2*(m-1)*P*Q-c*Q.sq())/den
 dr=(c*P-Q).sq()/den
 return dr*(pd+pp.sq())+dp*pp+da
i=np.arange(len(a)-1,dtype=np.int64);wl=np.zeros(len(i));wh=np.ones(len(i))
verified=0;largest=-np.inf
for depth in range(24):
 # chunk for moderate memory, no omitted cells
 bad_i=[];bad_l=[];bad_h=[]
 for j in range(0,len(i),40000):
  ii=i[j:j+40000];ll=wl[j:j+40000];hh=wh[j:j+40000]
  z=check(ii,ll,hh);good=z.h<0
  if np.any(good):
   verified+=int(np.sum(good));largest=max(largest,float(z.h[good].max()))
  bad_i.append(ii[~good]);bad_l.append(ll[~good]);bad_h.append(hh[~good])
 i=np.concatenate(bad_i);wl=np.concatenate(bad_l);wh=np.concatenate(bad_h)
 print('depth',depth,'verified',verified,'failed',len(i),'max_verified_upper',largest,flush=True)
 if len(i)==0:
  print('PASS all intervals strictly negative; exact rational mean confirmed',flush=True);break
 if len(i)>2_000_000:raise SystemExit('Too many intervals; no certificate yet')
 mid=(wl+wh)/2
 # dyadic subdivision, exactly representable
 i=np.repeat(i,2);wl=np.column_stack([wl,mid]).reshape(-1);wh=np.column_stack([mid,wh]).reshape(-1)
else:raise SystemExit('FAIL unresolved intervals')
