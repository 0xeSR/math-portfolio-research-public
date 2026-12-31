from fractions import Fraction as F
from decimal import Decimal, getcontext
def c(d): return F(28,1000) if d==2 else F(9,1000) if d==3 else F(0) if d==4 else F(14,10000) if d==5 else F(3,1000) if d==6 else F(55,10000)
def log_bounds(x,N=180):
    x=F(x)
    if x<1:
        a,b=log_bounds(1/x,N);return -b,-a
    # range reduction gives convergence uniform in x
    if x>2:
        a,b=log_bounds(x/2,N);z,w=log_bounds(2,N);return a+z,b+w
    t=(x-1)/(x+1)
    a=2*sum((t**(2*k+1)/F(2*k+1) for k in range(N)),F(0))
    return a,a+2*t**(2*N+1)/((2*N+1)*(1-t*t))
def exp_bounds(x,N=120):
    # x>=0: subsequent-term ratio bounded by x/(N+2)
    x=F(x);term=F(1);s=term
    for k in range(1,N+1):
        term*=x/k;s+=term
    return s,s+term*x/(N+1)/(1-x/(N+2))
for d in range(3,120):
    if d==4: continue
    R=F(9*d-1,d*(3*d+1));r0=min(F(1,8),F(1,d-2));x=16*d*c(d)
    for r in [R]+([r0] if r0<=R else []):
        ratio=F(27,8)**(4*d)*(r+F(1,d))**(16+2*d)/((1+r)**(9*d)*r**d)
        assert ratio>(1-x/256)**(-256),(d,r)
print('PASS enhanced degree charges')
ll,lu=log_bounds(F(27,8))
assert ll/2 > F(60815,100000)
l2,u2=log_bounds(2)
assert u2/2+F(1,16)<F(409074,1000000)
assert F(60815,100000)-F(48791+409074+116116,1000000)>c(2)+c(120)
assert F(60815,100000)-F(48791+428705+116116,1000000)>c(3)+c(120)
s=F(29,5);beta=F(1,16);K=90
elo,ehi=exp_bounds(s);eta_lo,eta_hi=1/ehi,1/elo
l4,u4=log_bounds(4)
for d in range(2,K+2):
    if d==4:continue
    if d<=K:
        lo,hi=log_bounds(F(d,4));lo+=F(max(0,4-d),8*d);hi+=F(max(0,4-d),8*d)
    else:lo,hi=1+s+F(3,8)-u4,1+s+F(3,8)-l4
    rhs=max(eta*delta for eta in (eta_lo,eta_hi) for delta in (lo,hi))
    assert c(d)/2-rhs>=beta*(F(1,d)-F(1,4)),d
qlo=eta_lo*(1+s+F(3,4)-4*u4)
assert qlo>F(3,500)
getcontext().prec=30
B=(Decimal(27)/8).sqrt()*(-Decimal(3)/500).exp()
print('PASS weighted-face charge, q lower > 3/500, B=',B)
