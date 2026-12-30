#!/usr/bin/env python3
"""Supplementary exact algebra/combinatorics for V6, not a formal proof."""
from fractions import Fraction as F
from itertools import product, combinations
# General mixed-port sign averages of factored covariance; test rational grids.
cases=0
for d in range(2,31):
    mu=F(1,d)
    for B in range(1,min(d,5)+1):
        gammas=[mu, min(F(1),F(B,d))]
        for r,s in product(range(3),repeat=2):
            for g in product(gammas,repeat=(r+s)):
                p1=F(1);p2=F(1)
                for i,x in enumerate(g):
                    if i<r:p1*=x
                    else:p2*=x
                for eta,xi in product((-1,1),repeat=2):
                    cov=(eta*p1-mu**2)*(xi*p2-mu**2)/(1-mu**4)
                    assert abs(cov)<=4*(F(B+1,d)**(r+s))
                    cases+=1
print("General good-purity covariance factor upper: PASS",cases,"rational cases.")
# Conditional independence of successful flags after the OR coupling.
for p in (F(1,4),F(2,5),F(7,16)):
    r=F(1,64);q=F(2,17);padd=p+(1-p)*r
    w={}; denom={}
    for X,Z in product((0,1),repeat=2):
        mass=(p if X else 1-p)*(r if Z else 1-r)
        Y=X or Z
        w[Y]=w.get(Y,F(0))+mass*(1+q/r)**Z
        denom[Y]=denom.get(Y,F(0))+mass
    assert w[True]/denom[True]==1+q/padd
    assert w[False]/denom[False]==1
    # Finite edge subset importance identity after conditional flag counting.
    for n in range(1,5):
        assert (w[True]/denom[True])**n==(1+q/padd)**n
print("Conditional-success flag identity (no q/r loss): PASS exact fractions.")
# Every mixed input/output unmarked split has an opposite-type pair crossing it.
# Remaining same-type splits are exactly two unmarked ports, as used by rank witness.
cases=0
for mask in range(16):
    unmarked=[i for i in range(4) if (mask>>i)&1]
    for k in range(1,len(unmarked)):
        for cut in combinations(unmarked,k):
            cut=set(cut); comp=set(unmarked)-cut
            if any((i<2)!=(j<2) for i in cut for j in comp):
                cases+=1
            else:
                assert len(unmarked)==2 and (all(i<2 for i in unmarked) or all(i>=2 for i in unmarked))
                cases+=1
print("Four-port split rank-witness cases: PASS",cases,"nontrivial oriented splits.")
# Exact power exponent rational arithmetic for quantitative bounds.
for d in range(2,20):
    a=8*d**4
    assert F(2,3*a)==F(1,12*d**4)
print("Quantitative Haar softness exponent: PASS.")

