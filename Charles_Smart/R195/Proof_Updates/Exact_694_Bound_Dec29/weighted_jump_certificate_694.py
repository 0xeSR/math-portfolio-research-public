"""Exact lower certificate combining weighted cap-area moment, cubic bound,
and neighbor-slope Jensen gap. Only integer and rational arithmetic."""
from fractions import Fraction as F
from math import isqrt,factorial
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 1800
assert N%10==0
S=10**26;T=10**40
v=F(347,500) # .694
k=F(257,5000); lam=F(6,625)
levels=[F(x,100) for x in [144,146,150,155,163,172,182,193,206,221,228,232,236,242,248,256,265,276,290,310,337,380,393,405,416,427,438,449,460,471]]
levels.append(levels[-1])
g0=[(1-2*k*l**3)/(3*l**4) for l in levels]
g1=[2*lam/(3*l) for l in levels]
p0=[F(4,3)/l+k*l*l/3 for l in levels]
p1=[-lam*l*l/3 for l in levels]
assert all(a+b*F(i*i,100)>=0 for i,(a,b) in enumerate(zip(g0,g1)))
# no cap cutoff for t>1.2 for all chosen l0:
for i,l in enumerate(levels):
 if i>=12: assert 2*v*F(i*i,100)>l*l/4
def fl(x): return S*x.numerator//x.denominator
def ce(x): return -fl(-x)
def sfl(x,scale=S): return isqrt(scale*scale*x.numerator//x.denominator)
def sce(x,scale=S):
 k0=sfl(x,scale)
 return k0 if k0*k0*x.denominator==scale*scale*x.numerator else k0+1
def ep(x,n):
 term=F(1);out=term
 for i in range(1,n+1):term*=-x/i;out+=term
 return out
J=12*N//10
elo=[fl(ep(F(j*j,N*N),23)) for j in range(J+1)]
ehi=[ce(ep(F(j*j,N*N),24)) for j in range(J+1)]
# use degree 101/102 Taylor at A<=9 for tight baseline upper/lower.
def polyI0(x):return F(1)
def polyI1(x):return x+1
def polyI2(x):return x*x+2*x+2
base=F(0)
for i in range(len(levels)):
 a=F(i*i,100);b=F((i+1)**2,100)
 coeffs=[p0[i],p1[i]-12*g0[i],-12*g1[i]]
 for c,fun in zip(coeffs,[polyI0,polyI1,polyI2]):
  lh=fun(a)*ep(a,101 if c>=0 else 102)
  rh=F(0) if i==len(levels)-1 else fun(b)*ep(b,102 if c>=0 else 101)
  base+=c*(lh-rh)
# generic lower or upper monomial coefficient C*q^-pow, with pow∈{0,1,3/2}.
# A negative coefficient uses qlo and high t for lower bound, qhi and low t for upper.
def term_coeff(C,pow,deg,qlo,qhi,lower,r):
 if C==0:return 0,False
 positive=C>0
 q=(qhi if positive==lower else qlo)
 if pow==0: fac=F(1)
 elif pow==1:fac=1/q
 elif pow==F(3,2):
  z=2*r/q
  root=F(sfl(z,T) if positive==lower else sce(z,T),T)
  fac=z*root
 else:raise AssertionError
 coeff=C*fac/N**deg
 return (fl(coeff) if lower else ce(coeff)),(positive!=lower)
def sum_monomials(terms,j):
 # tuple coeff, high-endpoint flag, degree
 return sum(a*(j if hi else j-1)**d for a,hi,d in terms)
acc=0
for i in range(1,N//2):
 qlo=F(i*(N-i),N*N);qhi=F((i+1)*(N-i-1),N*N)
 a0=sfl(2*qlo/v)
 for idx,l in enumerate(levels[:12]):
  js=idx*N//10+1
  th=l*l*qlo*N*N/(2*v);je=min((idx+1)*N//10,J,isqrt(th.numerator//th.denominator))
  if je<js:continue
  raw=[(4*k*v,1,3),(-4*lam*v,1,5),(2*g0[idx],F(3,2),4),(2*g1[idx],F(3,2),6),(-2*p0[idx],0,1),(-2*p1[idx],0,3)]
  terms=[(*term_coeff(C,p,d,qlo,qhi,True,v),d) for C,p,d in raw]
  for j in range(js,je+1):
   lo=max(0,a0+sum_monomials(terms,j))
   acc+=lo*elo[j]//S
base+=F(2*acc,S*N*N)
target=(1+6*k-F(48,5)*lam)*v
def deriv(r,lower):
 total=0
 for i in range(N//2):
  qlo=F(i*(N-i),N*N);qhi=F((i+1)*(N-i-1),N*N)
  # For upper at u=0, signed monomial bounds involving qlo=0 would diverge.
  # Bound all K integrands directly by sqrt(q/(2r)) when κ(A)>=0.
  # All active cap rectangles here have A<=1.44, hence κ(A)>0.
  if not lower and i==0:
   a0=sce(qhi/(2*r))
   for j in range(1,J+1):total+=-(-a0*ehi[j-1]//S)
   continue
  if lower and i==0:continue
  a0=sfl(qlo/(2*r)) if lower else sce(qhi/(2*r))
  for idx,l in enumerate(levels[:12]):
   js=idx*N//10+1
   th=l*l*qhi*N*N/(2*r);je=min((idx+1)*N//10,J,isqrt(th.numerator//th.denominator)+1)
   if je<js:continue
   raw=[(-4*k*r,1,3),(4*lam*r,1,5),(-3*g0[idx],F(3,2),4),(-3*g1[idx],F(3,2),6)]
   terms=[(*term_coeff(C,p,d,qlo,qhi,lower,r),d) for C,p,d in raw]
   for j in range(js,je+1):
    z=max(0,a0+sum_monomials(terms,j))
    total+=(z*elo[j]//S if lower else -(-z*ehi[j-1]//S))
 return F(2*total,S*N*N)/r
kv=deriv(v,True)
thresholds=[F(x,100) for x in [73,77,83,90,100,110,125,150,190,260,400]]
slopes=[max(F(0),kv-deriv(r,False)) for r in thresholds]
assert slopes==sorted(slopes)
def hinge_lower(r):
 L=6*F(173,250);ans=F(0)
 for i in range(16):
  c=sum(F(factorial(2*j+2)*factorial(2*(i-j)+2),2**(i+2)*factorial(2*i+5)) for j in range(i+1))
  ans+=L*(-1)**i*(L/r)**(i+1)*c/((i+1)*factorial(i+2))
 return ans
prev=F(0);bonus=F(0)
for r,d in zip(thresholds,slopes):
 h=hinge_lower(r);bonus+=(d-prev)*h;prev=d
 print('threshold',r,'slope',d,'hinge',h,flush=True)
out=base+bonus
print('N',N,'base',base,'bonus',bonus,'target',target,'total',out,'gap',out-target)
assert out>target
print('PASS')
