from fractions import Fraction as F
D=F(17,642);t=F(321,1250)
assert D==(4*t-1)/(4*t)
S=[(4,-5),(3,5),(3,-2),(2,1),(2,1),(2,-13),(1,-3)]
A=[49,-49,0]
for a,b in S:
 sq=[a*a,2*a*b,b*b];p=[1250*u-321*v for u,v in zip(sq,A)]
 C,B,Q=p;M=min(C,C+B*D/2,C+B*D+Q*D*D);assert M>0
 print('PASS polynomial',p,'min Bernstein',M)
 A=[u-v for u,v in zip(A,sq)]
assert A==[2,23,-234]
assert (1+t)*(t+F(1,2))<1
assert D< F(1,31)
for j in range(201):
 v=D*j/200
 x2,x3,x5,x7=2+v,3-2*v,5+6*v,7-7*v
 y3,y4,y5,y6=3-2*v,4-5*v,5-v,6-18*v
 rects=[(x3,x7,0,y4),(x2,x5,y4,7),(0,x3,0,y3),
 (0,x2,y3,y5),(0,x2,y5,7),(x5,x7,y4,y6),(x2,x3,y3,y4),
 (x5,x7,y6,7)]
 area=7*x7
 for i,(xl,xr,yl,yr) in enumerate(rects):
  assert 0<=xl<xr<=x7 and 0<=yl<yr<=7
  for l,r,b,u in rects[:i]:assert xr<=l or r<=xl or yr<=b or u<=yl
  if i<7:
   assert xr-xl==yr-yl
   assert (xr-xl)**2>=t*area
  else:assert xr==x7 and yr==7 and max((xr-xl)/(yr-yl),(yr-yl)/(xr-xl))<=1/t
  area-=(xr-xl)*(yr-yl)
 assert area==0
print('PASS improved fixed-corner macro on 201 exact parameter values')
