#!/usr/bin/env python3
from fractions import Fraction as F
from math import comb,factorial
from itertools import combinations,permutations

def formula(n,k):
 return comb(n,k)*sum((F(-1,n)**(k-a))*comb(k,a)*comb(n-a,k-a)*factorial(k-a) for a in range(k+1))
def direct(n,k):
 ss=list(combinations(range(n),k));neg=F(-1,n)
 return sum(prod(F(int(i==j))+neg for i,j in zip(S,Tp)) for S in ss for T in ss for Tp in permutations(T))
def prod(xs):
 p=F(1)
 for x in xs:p*=x
 return p
for n in range(2,7):
 for k in range(2,n+1):
  p=formula(n,k);assert p==direct(n,k) and p>0
  if k==2:assert p==F(n-1,2)
  print(n,k,p)
for n in range(2,101):
 assert formula(n,2)==F(n-1,2)
 for k in range(2,n+1):assert formula(n,k)>0
# Each full pairing with l same-group pairs has inclusion-exclusion coefficient
# Σ_a (-1)^a binom(l,a); test every l in a broad finite range.
for l in range(100):assert sum((-1)**a*comb(l,a) for a in range(l+1))==(l==0)
print('all exact tests PASS')
