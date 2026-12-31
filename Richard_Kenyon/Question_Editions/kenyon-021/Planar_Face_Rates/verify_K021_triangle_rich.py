from fractions import Fraction as F
# alternating series: 100 terms ends negative, lower Catalan
G=sum((-1)**k*F(1,(2*k+1)**2) for k in range(100))
atan=lambda q,n:sum((-1)**k*q**(2*k+1)/F(2*k+1) for k in range(n))
pihi=16*atan(F(1,5),9)-4*atan(F(1,239),2)
z=F(19,35)
loghi=2*sum(z**(2*k+1)/F(2*k+1) for k in range(20))+2*z**41/F(41)/(1-z*z)
# upper bound deficit, lower triangle-rich cycle penalty
assert F(4,81)+F(2,2187)>loghi-4*G/pihi
print('Exact positive rational margin:',float(F(4,81)+F(2,2187)-loghi+4*G/pihi))
