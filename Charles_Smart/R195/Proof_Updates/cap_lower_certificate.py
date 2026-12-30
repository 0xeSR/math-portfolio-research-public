#!/usr/bin/env python3
"""Exact integer lower Riemann certificate for the planar stationary cap inequality.
All arithmetic is rational or integer isqrt. No floating point affects the verdict.
"""
from fractions import Fraction as Q
from math import isqrt
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 1500
S=10**16
v=Q(679,1000)
kap=Q(256,6859)
psi0=Q(12,19)
# t ranges 0..1.1 (threshold max sqrt((19/8)^2/(8*v)) < 1.1).
J=11*N//10
exps=[]
for j in range(J+1):
    x=Q(j*j,N*N)
    term=Q(1); e=term
    for k in range(1,16):
        term*= -x/k
        e+=term
    assert e>0
    exps.append(e.numerator*S//e.denominator)
# rectangle [i/N,(i+1)/N] × [(j-1)/N,j/N].
# q=u(1-u), increasing on the first half; entire rectangle inside cap region.
acc=0
for i in range(1,N//2):
    qlo=Q(i*(N-i),N*N); qhi=Q((i+1)*(N-i-1),N*N)
    c=2*qlo/v
    base=isqrt(S*S*c.numerator//c.denominator)
    C=4*kap*v/qhi/Q(N**3)
    for j in range(1,J+1):
        # sqrt(2*v/qlo)*(j/N) <= 19/8
        if 128*v*j*j > 361*qlo*N*N: break
        pos=C*(j-1)**3
        pos_lo=pos.numerator*S//pos.denominator
        neg=2*psi0*Q(j,N)
        neg_hi=-(-neg.numerator*S//neg.denominator)
        lo=max(0,base+pos_lo-neg_hi)
        acc+=lo*exps[j]//S
bound=psi0+Q(2*acc,S*N*N)
need=(1+6*kap)*v
print("grid",N,"lower",bound,"target",need,"gap",bound-need)
assert bound>need
print("PASS")
