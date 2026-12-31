"""Exact interval exclusion of D horizontal flag-5 covariance on the whole square-tree lattice."""
from fractions import Fraction as F
from collections import defaultdict

RADIUS=15
L=65
# Each coefficient of (scale)/(denominator - weighted translations)
# is computed by a finite path sum with common denominator denom^(L+1).
def green(den,scale,steps,N,target):
    total=sum(w for _,_,w in steps)
    cur={(0,0):1}; sums={k:0 for k in target}
    power=den**N
    for j in range(N+1):
        for k in target:
            sums[k]+=scale*cur.get(k,0)*power
        if j==N:break
        newer=defaultdict(int)
        for (a,b),c in cur.items():
            for dx,dy,w in steps:newer[(a+dx,b+dy)]+=c*w
        cur=newer
        power//=den
    divisor=den**(N+1)
    tail=F(scale,den-total)*F(total,den)**(N+1)
    return {k:(F(v,divisor),F(v,divisor)+tail) for k,v in sums.items()}

# G(z)/P and G(z)/Q as in the source-derived kernel. D denom=11,
# unit six triangular translations; T multiply Q by 5 to avoid rational
# coefficients, giving 5/(65-5w-5w^-1-25z-14z^-1).
Dsteps=[(0,1,1),(0,-1,1),(1,0,1),(1,-1,1),(-1,0,1),(-1,1,1)]
Tsteps=[(0,1,5),(0,-1,5),(1,0,25),(-1,0,14)]

def need(x,y):
    return {(x,y),(x,y-1),(-x,-y),(-x,-y-1)}
def kernel(g,x,y):
    l,h=g[(x,y)];ll,hh=g[(x,y-1)]
    return 5*l-hh,5*h-ll

def cov(g,x,y):
    a,b=kernel(g,x,y);c,d=kernel(g,-x,-y)
    vals=[-j*k for j in (a,b) for k in (c,d)]
    return min(vals),max(vals)

D=green(11,1,Dsteps,L,need(1,0))
dlo,dhi=cov(D,1,0)
lo,hi=F(-2544,10**6),F(-2542,10**6)
assert lo<dlo<dhi<hi

displacements=[(x,y) for x in range(-RADIUS+1,RADIUS)
                     for y in range(-RADIUS+1,RADIUS)
                     if 0<abs(x)+abs(y)<RADIUS]
target=set()
for x,y in displacements:target|=need(x,y)
T=green(65,5,Tsteps,L,target)
below,above=0,0
min_gap=None
closest=None
for x,y in displacements:
    a,b=cov(T,x,y)
    assert b<lo or a>hi, (x,y,a,b)
    if b<lo:below+=1;gap=lo-b
    else:above+=1;gap=a-hi
    if min_gap is None or gap<min_gap:
        min_gap=gap;closest=(x,y,a,b)
assert min_gap>F(3,100000) # generous exact safety margin
# For |x|+|y|=d>=15, every path to any required G coefficient
# has length >=d-1, so |K| ≤6*(5/16)*(49/65)^(d-1).
tailbound=36*F(5,16)**2*F(49,65)**(2*(RADIUS-1))
assert tailbound < F(2,1000)
assert F(2,1000)<-hi

# Display conservative decimal intervals via outward rational integer rounding.
def show(a,b):
    scale=10**10
    x=(a.numerator*scale)//a.denominator
    y=-((-b.numerator*scale)//b.denominator)
    return f'[{x}/{scale},{y}/{scale}]'
print('PASS exact D(1,0) up-mark covariance in',show(dlo,dhi),'contained in',show(lo,hi))
print('PASS',len(displacements),'nonzero T displacements with Manhattan distance <',RADIUS,
      'all excluded by exact interval,',below,'below and',above,'above D interval')
x,y,a,b=closest
print('closest tree displacement',x,y,'certified covariance',show(a,b))
print('PASS strict finite exclusion margin > 3e-5')
print('PASS all remaining T covariances absolute value <.002 by exact geometric path bound')
