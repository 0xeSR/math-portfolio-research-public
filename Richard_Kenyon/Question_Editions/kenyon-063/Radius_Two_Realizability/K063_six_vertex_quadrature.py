import math
from scipy.integrate import quad
t=math.pi/3
def F(beta):
    c=beta/2
    a0=c+math.asin(.5-math.sin(c))
    a1=t/2 if beta<=2*t else (beta-t)/2
    base=t*t/2 if beta<=2*t else (3*t-beta)**2/2
    if a1>=a0:return base
    def f(a):
        ss=math.sin(c); u=math.sin(c-a)
        if u<=0:return 0.
        arg=(ss*ss+u*u-.25)/(2*ss*u)
        return math.acos(min(1,max(-1,arg)))
    return base+4*quad(f,a1,a0,epsabs=1e-12,epsrel=1e-12)[0]
I=sum(quad(F,lo,hi,epsabs=1e-10,epsrel=1e-10)[0] for lo,hi in [(t,2*t),(2*t,3*t)])/t**3
I1=sum(quad(lambda b:(b/t)*F(b),lo,hi,epsabs=1e-10,epsrel=1e-10)[0] for lo,hi in [(t,2*t),(2*t,3*t)])/t**3
print('I',I,'I1',I1,'mean b',I1/I,'B fixed vol',2*(157/3-(4*I-I1))/6**4)
from fractions import Fraction
for q in [100,1000,10000,1000000]:print(q,Fraction(I1).limit_denominator(q))
