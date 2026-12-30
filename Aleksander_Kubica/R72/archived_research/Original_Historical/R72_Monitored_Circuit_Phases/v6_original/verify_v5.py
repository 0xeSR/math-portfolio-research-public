#!/usr/bin/env python3
"""Exact finite algebra checks for V5 (not substitutes for the proofs)."""
from fractions import Fraction as F
from itertools import product, combinations
for d in range(2, 101):
    mu=F(1,d)
    pi={s:(1+s*mu)/2 for s in (-1,1)}
    def c(sign):
        eta=sign[0]*sign[1]; xi=sign[2]*sign[3]
        return (1+eta*xi)/(1+eta*mu*mu)-1
    for sign in product((-1,1),repeat=4):
        eta=sign[0]*sign[1]; xi=sign[2]*sign[3]
        assert c(sign)==(eta-mu*mu)*(xi-mu*mu)/(1-mu**4)
        for n in range(5):
            for ports in combinations(range(4),n):
                avg=F(0)
                for vals in product((-1,1),repeat=n):
                    z=list(sign); w=F(1)
                    for j,s in zip(ports,vals):z[j]=s;w*=pi[s]
                    avg+=w*c(z)
                a=sum(j<2 for j in ports); b=n-a
                if a==2 or b==2:assert avg==0
                else:
                    assert abs(avg)<=((1+mu)**2)/(1-mu**4)*mu**n
                    assert abs(avg)<=4*mu**n
print("Exact factorization and every partial-port averaging bound: d=2..100 PASS")
# Secular equations: for lam=(.8,.1,.1), fixed diagonal (.8,.1,.1)
# and changed diagonal (.9,.05,.05). Both denominators positive at root.
# (lam0+lam1+lam2)m + lam0*s1+(lam1+lam2)*s0 = (m+s0)(m+s1)
lam0=F(4,5); lam12=F(1,5)
def poly(s0,s1):
    return (F(1),s0+s1-1,s0*s1-lam0*s1-lam12*s0)
assert poly(F(4,5),F(1,10))==(1,F(-1,10),F(-4,25))
assert poly(F(9,10),F(1,20))==(1,F(-1,20),F(-7,40))
assert 281-261==20 and 20**2<16*65  # sqrt281 < 1+2sqrt65
print("Qutrit secular polynomials and strict changed-POVM inequality: PASS")
# Full matching exact Clifford rational values.
D=518400
assert D**4==72220413630873600000000
assert F(42465603214953676800000,D**4)==F(147,250)
assert F(43332248178524160000000,D**4)==F(3,5)
assert F(3,5)-F(147,250)==F(3,250)
assert F(7705965432,10**12)-F(16,100*101)>F(612,100000)
print("Full-matching exact entropy fractions and rational Haar lower gap: PASS")
