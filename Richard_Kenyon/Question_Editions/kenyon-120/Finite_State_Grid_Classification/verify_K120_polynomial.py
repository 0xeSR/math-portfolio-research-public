from math import comb
from fractions import Fraction
for k in range(11):
    L=[1]*(k+1)
    for n in range(101):
        for i,v in enumerate(L):
            assert v==sum(comb(n,j)*2**(n-j) for j in range(min(i,n)+1))
        if k and n:
            r=Fraction(2**n,L[k])
            assert r>0 and r<=1
        L=[2*L[0]]+[2*L[i]+L[i-1] for i in range(1,k+1)]
print("6666 exact integer state/length formulas PASS")
