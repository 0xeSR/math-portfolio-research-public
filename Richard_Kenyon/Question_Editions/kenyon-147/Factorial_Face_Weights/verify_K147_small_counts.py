#!/usr/bin/env python3
# Enumerate quadrant walks independently, exact integer comparisons at κ=1,2.
from collections import Counter
from math import comb, factorial
from fractions import Fraction
for N in range(2,10):
 counts=Counter();weights={1:Counter(),2:Counter()}
 def rec(x,y,j,ws,word):
  if j==N:
   if (x,y)==(0,0):
    F=len(ws);L=N-F;s=F-2
    assert F>=2 and sum(ws)==2*L and max(ws)<=L
    ordered=sorted(ws,reverse=True)
    t=sum(ordered[2:])
    counts[(s,t)]+=1
    W=1
    for w in ws:W*=factorial(w+2)
    for k in weights:weights[k][(s,t)]+=W**k
   return
  rem=N-j-1
  if y>0 and y-1<=rem:rec(x+1,y-1,j+1,ws,word)
  if y<=rem:
   for a in range(x+1):
    for b in range(rem-y+1):
     rec(x-a,y+b,j+1,ws+[a+b],word)
 rec(0,0,0,[],[])
 for (s,t),cnt in counts.items():
  if s==0:
   assert t==0 and cnt==1
   continue
  bd=comb(N,s)*(s+t+1)**2*(t+1)**3*comb(t+2*s-1,t)
  assert cnt<=bd
  if t==0 and s<N-2:assert cnt==comb(N,s)
  if s+t<N:
   for k in weights:
    right=bd*2**(k*s)*(Fraction(factorial(N-s),factorial(N))**(2*k))*(Fraction(t+2,N-s-t)**(k*t))
    left=Fraction(weights[k][(s,t)],factorial(N)**(2*k))
    assert left<=right,(N,s,t,k,left,right)
 print(N,sum(counts.values()),len(counts),'PASS')
