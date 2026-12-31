"""Exact rational circular polynomial powers; high-precision phase identities.
Finite diagnostic for K181_unrestricted_circular_alias_criterion.md."""
from fractions import Fraction as F
import mpmath as mp
import random
mp.mp.dps=160
rng=random.Random(181)
def mul(a,b):
    M=len(a);out=[F(0)]*M
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y: out[(i+j)%M]+=x*y
    return out
def power(a,n):
    out=[F(0)]*len(a);out[0]=F(1)
    while n:
        if n%2:out=mul(out,a)
        n//=2
        if n:a=mul(a,a)
    return out
def mpf(v):return mp.mpf(v.numerator)/v.denominator
def char(blocks,r,m):
    z=mp.exp(2j*mp.pi*r/m)
    value=0
    for block in blocks:
        first,length=block[0],len(block)
        phase=mp.exp(2j*mp.pi*r*mpf(first)/m)
        value+=phase*(length if r%m==0 else (1-z**length)/(1-z))
    return value
def blocks(S):
    out=[]
    for k in sorted(S):
        if out and out[-1][-1]+1==k:out[-1].append(k)
        else:out.append([k])
    return out
def chk(a,b,scale=1):
    assert abs(a-b) <= mp.mpf("1e-75")*max(mp.mpf(1),abs(a),abs(b),scale), (a,b)
cases=0; modes=0; coefficients=0; positive=0;negative=0; both=0
for case in range(60):
    m=rng.randrange(13,24);n=rng.randrange(2,9);b=rng.choice([F(1,11),F(1,3),F(1,2),F(5,7),F(4,5)]);A=rng.choice([F(1,11),F(1),F(4,3),F(4),F(30),F(1000)])
    if case%3==0:A=F(2)**rng.randrange(0,n+3)
    sig=rng.randrange(2);tau=rng.randrange(2);M=2*m
    bn=mpf(b);An=mpf(A);L=mp.log(An);u=2*bn/(1-bn)**2
    psi=lambda th:n*mp.log1p(u*(1-mp.cos(th)))/2
    tstar=mp.acos(1-mp.expm1(2*L/n)/u) if 0<L<psi(mp.pi) else (mp.mpf(0) if L<=0 else mp.pi)
    raw=[F(i)+F(sig,2) for i in range(-m//2, m-m//2)]
    # center consistently modulo m; avoid Python floor ambiguity
    ks=[k+m if k < -F(m,2) else k-m if k>=F(m,2) else k for k in raw]
    assert len(set(ks))==m
    theta={k:2*mp.pi*mpf(k)/m for k in ks}
    P=[];N=[];E=[]
    gamma=min(mp.mpf(1),n*u/(m*m*(1+2*u)))
    for k,th in theta.items():
        radial=L-psi(abs(th))
        if abs(abs(th)-tstar)<=4*mp.pi/m:E.append(k)
        else:
            assert abs(radial)>gamma
            (P if radial>0 else N).append(k)
    assert len(E)<=12
    positive+=bool(P);negative+=bool(N);both+=bool(P and N)
    dp=[char(blocks(P),r,m) for r in range(M)]
    dn=[char(blocks(N),r,m) for r in range(M)]
    for r in range(M):
        chk(dp[r],sum(mp.exp(1j*r*theta[k]) for k in P))
        chk(dn[r],sum(mp.exp(1j*r*theta[k]) for k in N))
    geo=[(1-b)*b**r/(1-b**M) for r in range(M)]
    inv=[F(1)/(1-b),-b/(1-b)]+[F(0)]*(M-2)
    for j in [1,2,rng.randrange(3,6)]:
        ps=power(geo,n*j);aa=power(inv,n*j)
        assert sum(ps)==1 and min(ps)>=0
        pp=sum(mpf(r)*dn[i] for i,r in enumerate(ps))
        ap=sum(mpf(r)*dp[(-i)%M] for i,r in enumerate(aa))
        # Compare the two exact structural kernels with their direct definitions.
        pp_direct=sum(((1-bn)/(1-bn*mp.exp(1j*theta[k])))**(n*j) for k in N)
        ap_direct=sum(((1-bn*mp.exp(-1j*theta[k]))/(1-bn))**(n*j) for k in P)
        chk(pp,pp_direct);chk(ap,ap_direct)
        for l in range(5):
            folded=(-1)**(tau*j)*j**(l-1)*(An**j*pp+(-1)**l*An**(-j)*ap)
            direct=(-1)**(tau*j)*j**(l-1)*(An**j*pp_direct+(-1)**l*An**(-j)*ap_direct)
            chk(folded,direct)
            modes+=1
        coefficients+=2*M
    cases+=1
print(f"PASS {cases} mixed-parameter radial splits (P nonempty {positive}, N nonempty {negative}, both {both}); {modes} full signed derivative modes; {coefficients} exact rational modular coefficients; interval character and radial gap checks.")
