"""Exact certificate for a fixed-mask monitored Haar cycle-opening entropy reversal.
Author: Sai Suhas Rangineeni. Developed with AI assistance.
Python 3 standard library only; decisions use arbitrary precision integers/Fraction.
Companion proof: cycle_reversal_V6_alternate_replay.md.
"""
from math import factorial, comb, prod, lcm
from fractions import Fraction as Q
from itertools import permutations
import hashlib

N = 100
PERMS = [(p,(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4)))
         for p in permutations(range(4))]

def partitions4(n):
    for a in range(n,-1,-1):
        for b in range(min(a,n-a),-1,-1):
            for c in range(min(b,n-a-b),(n-a-b+1)//2-1,-1):
                d=n-a-b-c
                if 0<=d<=c: yield (a,b,c,d)

def shift4(nu): return [nu[i]+3-i for i in range(4)]
def vandermonde(z): return prod(z[i]-z[j] for i in range(4) for j in range(i+1,4))
def dim4(nu):
    v=vandermonde(shift4(nu)); assert v%12==0
    return v//12

def specht4(n,nu):
    z=shift4(nu); a=factorial(n)*vandermonde(z); b=prod(factorial(x) for x in z)
    assert a%b==0
    return a//b

def kronecker_two_rows(nu,m):
    # (1-x)(1-y) s_nu(1,x,y,xy) has low-quadrant coefficients g.
    # Weyl numerator determinant, exact sparse bivariate monomials.
    ex=shift4(nu); num={}
    for p,sg in PERMS:
        i,j=ex[p[1]]+ex[p[3]],ex[p[2]]+ex[p[3]]
        num[i,j]=num.get((i,j),0)+sg
    # Divide x-y separately on each total-degree diagonal and shift xy.
    R=[[0]*(m+1) for _ in range(m+1)]
    for (a,b),v in num.items():
        if not v: continue
        diagonal=a+b-3
        for i in range(max(0,diagonal-m,a-1),min(m,diagonal)+1):
            R[i][diagonal-i]-=v
    # Remaining denominator (1-x)(1-y)(1-xy), formal power series.
    for i in range(1,m+1):
        for j in range(m+1): R[i][j]+=R[i-1][j]
    for i in range(m+1):
        for j in range(1,m+1): R[i][j]+=R[i][j-1]
    for i in range(1,m+1):
        for j in range(1,m+1): R[i][j]+=R[i-1][j-1]
    assert all(v>=0 for row in R for v in row)
    return R

def moments(n):
    m=n//2
    d=[n-2*j+1 for j in range(m+1)]
    f=[comb(n,j)-(comb(n,j-1) if j else 0) for j in range(m+1)]
    B=comb(n+3,3)
    # Moments of M = Psi F^T Phi† (transpose convention does not change them).
    EM=[Q(d[j]**4, f[j]**2*B**2*dim4((n-j,j,0,0))) for j in range(m+1)]
    ed=lcm(*(q.denominator for q in EM))
    ew=[q.numerator*(ed//q.denominator) for q in EM]
    irreps=[(nu,specht4(n,nu),dim4(nu)) for nu in partitions4(n)]
    nd=lcm(*(D for _,_,D in irreps))
    numerator=[0]*(m+1)
    check=[[0]*(m+1) for _ in range(m+1)]
    for nu,fn,Dn in irreps:
        g=kronecker_two_rows(nu,m)
        # Restriction of U(4) irrep to U(2)×U(2), and Specht tensor product.
        assert sum(g[i][j]*d[i]*d[j] for i in range(m+1) for j in range(m+1))==Dn
        a=fn*fn*(nd//Dn)
        for i in range(m+1):
            numerator[i]+=a*sum(g[i][j]*ew[j] for j in range(m+1))
            for j in range(m+1): check[i][j]+=g[i][j]*fn
    assert all(check[i][j]==f[i]*f[j] for i in range(m+1) for j in range(m+1))
    open_s=[Q(d[i]**2*numerator[i],f[i]**2*ed*nd) for i in range(m+1)]
    # Closed branch is normalized rank-one M: Haar subblock Schur average.
    closed_s=[Q(d[i]**2,dim4((n-i,i,0,0))) for i in range(m+1)]
    def obs(s):
        return sum((f[i]*s[i] for i in range(m+1)),Q(0)), s[0]-(s[1] if n>=2 else 0)
    return *obs(open_s), *obs(closed_s)

def polymul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): out[i+j]+=x*y
    return out

def cheb_step(a,b,scale):
    c=polymul(b,[-2,2*scale]) # 2*(scale*x-1)*T_previous
    for i,x in enumerate(a): c[i]-=x
    return c

def evaluate(poly,mom): return sum((a*b for a,b in zip(poly,mom)),Q(0))

mp,mt,cp,ct=[Q(1)],[Q(2)],[Q(1)],[Q(2)]
Tp0,Tp1=[1],[-1,1] # T_k(p-1)
Tg0,Tg1=[1],[-1,2] # T_k(2*x-1)
S=CS=Q(0)
for n in range(1,N+1):
    p,tr,p1,tr1=moments(n)
    mp.append(p);mt.append(tr);cp.append(p1);ct.append(tr1)
    assert 0<=p<=2**n and 0<=tr<=2 and 0<=p1<=2**n and 0<=tr1<=2
    if n==1: assert p==tr==Q(1,4) and p1==tr1==1
    if n==2: assert p1==Q(16,15) and tr1==Q(11,15)
    if n>=2:
        Tp,Tg=cheb_step(Tp0,Tp1,1),cheb_step(Tg0,Tg1,2)
        Tp0,Tp1=Tp1,Tp;Tg0,Tg1=Tg1,Tg
        w=Q((-1)**n,n*(n*n-1))
        S+=w*(2*evaluate(Tp,mp)-evaluate(Tg,mt))
        CS+=w*(2*evaluate(Tp,cp)-evaluate(Tg,ct))

# H_open(nats)=ln 2+4*S+err_open, |err_open|<=8/[N(N+1)].
# H_closed(nats)=ln 2+CS+err_closed, |err_closed|<=2/[N(N+1)].
# The ln 2 terms cancel exactly. No transcendental approximation is needed.
center=CS-4*S
err=Q(10,N*(N+1))
lo,hi=center-err,center+err
# Prove strictly positive actual mean entropy gap, in nats.
assert lo>Q(67,10000)
# Also use ln2<7/10, e.g. first four positive terms of exp(7/10)>2.
assert sum(Q(7,10)**i/factorial(i) for i in range(4))>2
assert lo/Q(7,10)>Q(67,7000)
# Reproducibility fingerprint of exact rational center and interval endpoints.
payload='\n'.join(str(z) for z in (center,err,lo,hi)).encode('ascii')
print('CERTIFICATE PASS at N =',N)
print('Exact rational interval SHA256:',hashlib.sha256(payload).hexdigest())
print('Center nats (diagnostic float):',float(center))
print('Uniform tail nats (diagnostic float):',float(err))
print('Lower nats (diagnostic float):',float(lo))
print('Upper nats (diagnostic float):',float(hi))
print('Exact assertions: gap > 67/10000 nats and > 67/7000 bits')
