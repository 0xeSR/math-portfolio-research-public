from sympy import symbols, expand, cancel
from fractions import Fraction
from random import Random
u,x,g2,g3=symbols('u x g2 g3'); f=lambda x:4*x**3-g2*x-g3
d=x-u
# singleton halfperiod f(u)=0 implies g3=4u^3-g2u
one= -x-2*u+f(x)/(4*d*d)-(3*u*u-g2/4)/d
assert cancel(one.subs(g3,4*u**3-g2*u))==0
pair=-2*x-4*u+(f(x)+f(u))/(2*d*d)-f(u)/(d*d)-(6*u*u-g2/2)/d
assert cancel(pair)==0
print('PASS symbolic singleton/pair principal parts')
# Work with doubled cross coefficient B: form a m² + B mn + c n².
R=Random(985)
def red(A,B,C):
    k0=0
    while True:
        k=(B+A)//(2*A)
        C=C-k*B+k*k*A; B=B-2*k*A
        assert abs(B)<=A
        if C>=A: return (A,B,C,k0)
        A,B,C=C,-B,A;k0+=1
        assert k0<1000
for _ in range(100000):
    A=R.randrange(1,1<<R.randrange(1,80)); B=R.randrange(-2*A,2*A+1)
    C=B*B//(4*A)+R.randrange(1,1<<R.randrange(1,60))
    a,b,c,k=red(A,B,C)
    assert 4*a*c-b*b==4*A*C-B*B and abs(b)<=a<=c
    assert k<=A.bit_length()+1
print('PASS 100000 exact positive-form reductions, swap bound and discriminant')
# Count independent residue test in random 2x2 matrices
count=0
for a in range(-4,5):
 for b in range(-4,5):
  for c in range(-4,5):
   for e in range(-4,5):
    D=a*e-b*c
    if not (2<=D<=20 and ((a+e)**2<4*D or (b==0 and c==0 and a==e))): continue
    K={(r,s) for r in range(D) for s in range(D) if (a*r+b*s)%D==0 and (c*r+e*s)%D==0}
    assert len(K)==D and all(((-r)%D,(-s)%D) in K for r,s in K)
    ss=sum(1 for r,s in K if (2*r)%D==0 and (2*s)%D==0)
    assert (D-ss)%2==0 and ss in [1,2,4]
    count+=1
print('PASS',count,'kernel congruence counts and orbit sizes')
