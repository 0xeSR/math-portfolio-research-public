from fractions import Fraction as F
D=F(57,2500);t=F(2557,10000)
S=[(4,5),(3,2),(3,-5),(2,13),(2,-1),(2,-1),(1,3),(1,-18)]
A=[49,49,0]
for a,b in S:
 sq=[a*a,2*a*b,b*b];p=[10000*u-2557*v for u,v in zip(sq,A)]
 C,B,Q=p;M=min(C,C+B*D/2,C+B*D+Q*D*D)
 assert M>0;print('PASS polynomial',p,'min Bernstein',M)
 A=[u-v for u,v in zip(A,sq)]
assert A==[1,13,-558]
assert t*(1+31*D)<1-18*D
assert (1+t)*(t+F(1,2))<1
for j in range(201):
 s=D*j/200
 x2,x3,x5,x6,x7=2-s,3+2*s,5-6*s,6-24*s,7+7*s
 y3,y4,y5,y6=3+2*s,4+5*s,5+s,6+18*s
 rects=[(x3,x7,0,y4),(0,x3,0,y3),(x2,x5,y4,7),(x5,x7,y4,y6),
 (0,x2,y3,y5),(0,x2,y5,7),(x2,x3,y3,y4),(x5,x6,y6,7),(x6,x7,y6,7)]
 area=7*x7
 for i,(xl,xr,yl,yr) in enumerate(rects):
  assert 0<=xl<xr<=x7 and 0<=yl<yr<=7
  for l,r,b,u in rects[:i]:assert xr<=l or r<=xl or yr<=b or u<=yl
  if i<8:
   assert xr-xl==yr-yl
   assert (xr-xl)**2>=t*area
  else:
   assert xr==x7 and yr==7 and (xr-xl)/(yr-yl)<=1/t
  area-=(xr-xl)*(yr-yl)
 assert area==0
print('PASS fixed-corner macro on 201 exact parameter values')
