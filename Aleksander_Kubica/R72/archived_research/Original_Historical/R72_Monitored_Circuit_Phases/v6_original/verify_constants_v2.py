#!/usr/bin/env python3
"""Exact arithmetic checks for the explicit low-rate bound in v2.

The core proof is analytic; this verifies the finite rational clean-cell
profile and numerical constants without floating-point arithmetic.
"""
from fractions import Fraction as F
Q=10**30
k,r,H=500,92,80
a=[5*Q]*(k+1)
for x in range(2,k+1):
    b=[5*Q]*(k+1)
    for y in range(2,k+1):
        p=a[y]*b[y-1]
        num=5*Q*(Q*Q+p)
        den=9*Q*Q+p
        b[y]=(num+den-1)//den
    a=b
prod=1
den=1
for y in range(2,k+1):
    prod*=a[y]
    den*=Q
assert prod<5910*den
assert F(8,3)*5910**2<10**8
eps_num=2*sum(a[y]-Q for y in range(r+1,k+1))
assert eps_num==18586314909386902
assert eps_num<18600000000000000
eps=F(eps_num,Q)
C0=10**8
residual=7*C0*eps+4*C0*F(1,2**H)+(2*r+2)*F(1,2**(k-5*r-2))
assert residual<F(131,10**7)
eta=F(1,2**8)
assert residual<eta**2

# Relative second-moment perturbation: (1+δ)^n-1 <= 2 n δ
# for n δ <= 1/2, by e^x-1 <= 2x. Corner subtraction adds <=4.
delta=F(1,2**80)
assert k*k*delta<=F(1,2)
assert residual+8*C0*k*k*delta<eta**2

p0=F(1,2**24)
M=2*k*(k-1)
a0=eta+M*p0
assert a0==F(564536,2**24)
assert a0<F(7,200)
bundle=4*2**k*p0**(k-H-2*r+1)
assert bundle==F(1,2**5186)
assert a0*a0+bundle<F(1,27**2)
assert F(1,2**((H+r)//2))<F(1,27)
assert F(99,4)*F(1,27)==F(11,12)
assert F(99,4)*F(21,20)*F(1,27)==F(77,80)
assert 64*65**512*20**256<64**512*21**256
assert (eta+F(M+k*k,2**25))**2+bundle<F(1,27**2)

print("PASS: exact clean profile product floor",prod//den,"< 5910")
print("PASS: exact interior epsilon numerator",eps_num,"over 10^30")
print("PASS: clean residual covariance < 2^-16; rare moment perturbation slack")
print("PASS: p0=2^-24 dirty and bundle weights < 1/27")
print("PASS: animal bases 11/12 and 77/80; exact family multiplicity inequality")
print("PASS: rare first-design gate defects at p, defect rate <= 2^-25")

