"""Exact integer/rational lower bound using neighboring-slope Poisson gaps.
No random sample or floating-point operation enters the verdict.
"""
from fractions import Fraction as F
from math import isqrt,factorial
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 2000
assert N%10==0
S=10**25;T=10**40
v=F(173,250)
L0=F(13,5)
kappa=1/(2*L0**3)
levels=[F(x,100) for x in [146,148,152,157,164,173,183,194,207,221,236,251,260]]
gammas=[(1-2*kappa*l**3)/(3*l**4) for l in levels]
psis=[1/l+kappa*l*l+g*l**3 for l,g in zip(levels,gammas)]
assert all(g>=0 for g in gammas)
def fl(x): return S*x.numerator//x.denominator
def ce(x): return -fl(-x)
def sqrtfl(x,scale=S): return isqrt(scale*scale*x.numerator//x.denominator)
def sqrtce(x,scale=S):
    k=sqrtfl(x,scale)
    return k if k*k*x.denominator==scale*scale*x.numerator else k+1
def ep(x,n):
    term=F(1);out=term
    for k in range(1,n+1):term*=-x/k;out+=term
    return out
J=12*N//10
elo=[fl(ep(F(j*j,N*N),21)) for j in range(J+1)]
ehi=[ce(ep(F(j*j,N*N),22)) for j in range(J+1)]
assert min(elo)>0
base=F(0)
for i in range(12):
    x,y=F(i*i,100),F((i+1)**2,100)
    base+=psis[i]*(ep(x,21)-ep(y,22))
    base-=12*gammas[i]*((1+x)*ep(x,22)-(1+y)*ep(y,21))
base+=psis[-1]*ep(F(36,25),21)
# Lower bound F(v) minus cubic charge (same method as pointwise certificate).
acc=0
neg=[[ce(2*ps*F(j,N)) for j in range(J+1)] for ps in psis]
for i in range(1,N//2):
    qlo=F(i*(N-i),N*N);qhi=F((i+1)*(N-i-1),N*N)
    a0=sqrtfl(2*qlo/v)
    p3=fl(4*kappa*v/(qhi*N**3))
    root=F(sqrtfl(2*v/qhi,T),T)
    for idx,(ell,gamma) in enumerate(zip(levels,gammas)):
        js=idx*N//10+1
        je=min((idx+1)*N//10,J,isqrt((ell*ell*qlo*N*N/(2*v)).numerator//(ell*ell*qlo*N*N/(2*v)).denominator))
        if je<js:continue
        p4=fl(2*gamma*(2*v/qhi)*root/N**4)
        for j in range(js,je+1):
            z=j-1
            lo=max(0,a0+p3*z**3+p4*z**4-neg[idx][j])
            acc+=lo*elo[j]//S
base+=F(2*acc,S*N*N)
target=(1+6*kappa)*v
def deriv(r,lower):
    """Bound K(r)=-F'(r) (note F is defined BEFORE cubic charge)."""
    total=0
    for i in range(N//2):
        qlo=F(i*(N-i),N*N);qhi=F((i+1)*(N-i-1),N*N)
        if lower and not qlo:continue
        # integrand after t substitution:
        # e^-t²/r * [sqrt(q/(2r))−4 κ r t³/q−3γ(2r/q)^(3/2)t⁴]_+
        if lower:
            a0=sqrtfl(qlo/(2*r))
            p3=ce(4*kappa*r/(qlo*N**3))
            qneg=qlo;root=F(sqrtce(2*r/qneg,T),T)
        else:
            a0=sqrtce(qhi/(2*r))
            p3=fl(4*kappa*r/(qhi*N**3))
            qneg=qhi;root=F(sqrtfl(2*r/qneg,T),T)
        for idx,gamma in enumerate(gammas):
            js=idx*N//10+1; je=min((idx+1)*N//10,J)
            if je<js:continue
            z4=3*gamma*(2*r/qneg)*root/N**4
            p4=ce(z4) if lower else fl(z4)
            # Integrand certainly zero outside cap cutoff even for qhi.
            tlim=levels[idx]**2*qhi*N*N/(2*r)
            je=min(je,isqrt(tlim.numerator//tlim.denominator)+1)
            for j in range(js,je+1):
                z=j if lower else j-1
                val=max(0,a0-p3*z**3-p4*z**4)
                if lower: total+=val*elo[j]//S
                else: total+=-(-val*ehi[j-1]//S)
    return F(2*total,S*N*N)/r
kv=deriv(v,True)
thresholds=[F(x,10) for x in [8,9,11,14,20,30]]
slopes=[]
for r in thresholds:
    slopes.append(max(F(0),kv-deriv(r,False)))
assert slopes==sorted(slopes)
def hinge_lower(r):
    # Exact lower from expanding the hypoexponential density on the triangle.
    # E[(L/T-r)_+] = L int_0^{L/r} z^-2 P(T<z) dz.
    # Taylor odd order gives a lower polynomial; beta-integrate U exactly.
    L=6*F(69,100)
    ans=F(0)
    for k in range(16):
        c=sum(F(factorial(2*j+2)*factorial(2*(k-j)+2),
                  2**(k+2)*factorial(2*k+5)) for j in range(k+1))
        ans+=L*(-1)**k*(L/r)**(k+1)*c/((k+1)*factorial(k+2))
    return ans
previous=F(0);bonus=F(0)
for r,d in zip(thresholds,slopes):
    h=hinge_lower(r)
    bonus+=(d-previous)*h
    previous=d
    print('threshold',r,'cumulative slope lower',d,'hinge lower',h)
total=base+bonus
print('N',N,'base',base,'bonus',bonus,'target',target,'total',total,'gap',total-target)
assert total>target
print('PASS')
