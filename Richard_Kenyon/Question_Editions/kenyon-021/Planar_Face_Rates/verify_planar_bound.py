from fractions import Fraction as F
from decimal import Decimal, getcontext
N=256
def c(d):
    return F(9,1000) if d in (2,3) else F(0) if d==4 else F(14,10000) if d==5 else F(3,1000)
for d in range(3,120):
    if d==4: continue
    R=F(9*d-1,d*(3*d+1))
    r0=min(F(1,8),F(1,d-2))
    candidates=[R]+([r0] if r0<=R else [])
    x=16*d*c(d)
    for r in candidates:
        ratio=F(27,8)**(4*d)*(r+F(1,d))**(16+2*d)/((1+r)**(9*d)*r**d)
        assert ratio > (1-x/N)**(-N), (d,r)
print('PASS exact rational endpoint inequalities d=3..119')
for d in range(2,1000): assert d*(c(d)-F(13,5000))>=-F(6,1000)*(d-4) if d!=4 else True
v=F(13,5000)*F(6,31)+F(1,31*1024)
assert v>F(1,1900)
getcontext().prec=30
B=(Decimal(27)/8).sqrt()*(-Decimal(1)/1900).exp()
print('PASS degree-charge, crossing, bound',v,B)
