#!/usr/bin/env python3
"""Exact rational lower cap-moment certificate, no floating point.
This improves the stationary moment lower bound, not the 3/4 decision.
"""
from fractions import Fraction as F
from math import isqrt
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 3000
assert N%10==0
S=10**24
T=10**40
v=F(1712,2500)
L0=F(13,5)
kappa=1/(2*L0**3)
levels=[F(x,100) for x in [146,148,152,157,164,173,183,194,207,221,236,251,260]]
gammas=[(1-2*kappa*l**3)/(3*l**4) for l in levels]
psis=[1/l+kappa*l*l+g*l**3 for l,g in zip(levels,gammas)]
assert all(g>=0 for g in gammas)
def low(x): return (S*x.numerator)//x.denominator
def ceil(x): return -low(-x)
def sqrt_low(x,scale): return isqrt(scale*scale*x.numerator//x.denominator)
def exppoly(x,n):
    term=F(1);out=term
    for k in range(1,n+1):
        term*= -x/k;out+=term
    return out
# exp lower bound at right endpoint of the rectangle.
expvals=[low(exppoly(F(j*j,N*N),21)) for j in range(12*N//10+1)]
assert min(expvals)>0
# Baseline expectation minus the area-dependent cubic moment charge.
base=F(0)
for i in range(12):
    a,b=F(i,10),F(i+1,10)
    x,y=a*a,b*b
    # ψ P(t in interval) lower; 12 γ E[t² indicator] upper.
    base+=psis[i]*(exppoly(x,21)-exppoly(y,22))
    base-=12*gammas[i]*((1+x)*exppoly(x,22)-(1+y)*exppoly(y,21))
base+=psis[-1]*exppoly(F(36,25),21)
# Excess lower rectangle integral, including U symmetry.
acc=0
neg=[[ceil(2*ps*F(j,N)) for j in range(12*N//10+1)] for ps in psis]
for i in range(1,N//2):
    qlo=F(i*(N-i),N*N);qhi=F((i+1)*(N-i-1),N*N)
    a0=sqrt_low(2*qlo/v,S)
    p3=low(4*kappa*v/(qhi*N**3))
    root=F(sqrt_low(2*v/qhi,T),T)
    for idx,(ell,gamma) in enumerate(zip(levels,gammas)):
        j_start=idx*N//10+1
        # For last interval A>=1.44 the cap restriction never binds.
        j_end=min((idx+1)*N//10,12*N//10)
        threshold=ell*ell*qlo*N*N/(2*v)
        j_end=min(j_end,isqrt(threshold.numerator//threshold.denominator))
        if j_end<j_start: continue
        p4=low(2*gamma*(2*v/qhi)*root/N**4)
        for j in range(j_start,j_end+1):
            z=j-1
            lo=max(0,a0+p3*z**3+p4*z**4-neg[idx][j])
            acc+=lo*expvals[j]//S
bound=base+F(2*acc,S*N*N)
target=(1+6*kappa)*v
print('N=',N,'v=',v,'lower=' ,bound,'target=',target,'gap=',bound-target)
assert bound>target
print('PASS')
