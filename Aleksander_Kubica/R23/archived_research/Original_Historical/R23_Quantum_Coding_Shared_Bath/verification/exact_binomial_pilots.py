from math import comb
from fractions import Fraction as F
m=0
for n in range(1,101):
 for w in range(n+1):
  masses=[comb(n,j)*w**j*(n-w)**(n-j) for j in range(n+1)]
  assert sum(masses)==n**n
  assert masses[w]==max(masses) and (n+1)*masses[w]>=n**n
  m+=1
print('Exact binomial mode and lower mass bound:',m,'cases PASS')
pcount=0
for p in [F(i,400) for i in range(1,101)]:
 for est in [p*j/10 for j in range(11)]:
  q=(p-est)/(1-F(4,3)*est)
  assert 0<=q<=p
  for t in [F(j,100) for j in range(26)]:
   u=t+q*(1-F(4,3)*t)
   assert u-p==(t-est)*(1-F(4,3)*q)
   assert abs(u-p)<=abs(t-est)
   pcount+=1
print('Exact pilot calibration and error contraction:',pcount,'cases PASS')
