"""Exact rational checks of local TP leakage polynomial and first-exit telescoping.
Not a symbolic proof of the asymptotic estimates.
"""
import sympy as s
from itertools import product
x,y=s.symbols('x y', real=True)
I=s.eye(2)
P=[I,s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-s.I],[s.I,0]]),s.diag(1,-1)]
def hs(A,B):return s.trace(A.conjugate().T*B)/2
def local(Ks):
    L=s.zeros(4)
    for a,b in product(range(4),repeat=2):
        for i,Ki in enumerate(Ks):
            for j,Kj in enumerate(Ks):
                c=hs(P[a],Ki*P[b]*Kj.conjugate().T)
                L[a,b]+=s.simplify(c*s.conjugate(c))*x**int(i>0)*y**int(j>0)
    return L.applyfunc(s.expand)
def chk(Ks):
    assert sum((K.conjugate().T*K for K in Ks),s.zeros(2))==I
    Q=sum((K.conjugate().T*K for K in Ks[1:]),s.zeros(2));p=s.trace(Q)/2
    L=local(Ks);u=s.ones(4,1)/2;Pi=s.eye(4)-u*u.T
    w=s.Matrix(1,4,lambda a,b:(s.trace(P[b]*Q*P[b]*Q)/2-p**2)/2)
    assert (u.T*L*Pi-(x-1)*(y-1)*w).applyfunc(s.simplify)==s.zeros(1,4)
    return L
AD=[s.diag(1,s.Rational(3,5)),s.Matrix([[0,s.Rational(4,5)],[0,0]])]
# reset with probability 1/4, exact TP, dominant identity not canonical but leakage identity holds any designated K0
RESET=[s.sqrt(3)/2*I,s.Matrix([[s.Rational(1,2),0],[0,0]]),s.Matrix([[0,s.Rational(1,2)],[0,0]])]
L=chk(AD);chk(RESET)
# two-site full pair Markov twirl; use normalized u and unnormalized v to stay rational
q=16;u=s.ones(q,1)/4;Pi=s.eye(q)-u*u.T;d0=s.zeros(q,1);d0[0]=1;v=Pi*d0
Ppair=s.zeros(q);Ppair[0,0]=1
for j,i in product(range(1,q),repeat=2):Ppair[j,i]=s.Rational(1,15)
L1=s.kronecker_product(L,s.eye(4));L2=s.kronecker_product(s.eye(4),L)
factors=[Ppair,L1,L2,Ppair,L1,L2]
# evaluate first exit at exact rational x,y choices (symbolic local check above)
for xx,yy in [(s.Rational(1,3),s.Rational(5,4)),(1,s.Rational(2,3)),(2,3)]:
    Fs=[A.subs({x:xx,y:yy}) for A in factors]
    K=s.eye(q)
    for A in Fs:K=A*K
    vcur=v;exc=s.zeros(q,1)
    for j,A in enumerate(Fs):
        z=A*vcur
        uterm=u*(u.T*z)[0]
        nxt=uterm
        for B in Fs[j+1:]:nxt=B*nxt
        exc+=nxt;vcur=Pi*z
    assert K*v==vcur+exc
# exact boundary algebra arbitrary coefficients
F=sum((s.Integer((i+2)*(j+3)-i*j)*x**i*y**j for i in range(5) for j in range(5)))
G=s.Poly((x-1)*(y-1)*F,x,y);F=s.Poly(F,x,y)
for lo,hi in [(1,3),(0,4),(2,2)]:
    lhs=sum(G.coeff_monomial(x**i*y**j) for i in range(lo,hi+1) for j in range(lo,hi+1))
    def c(i,j): return 0 if min(i,j)<0 else F.coeff_monomial(x**i*y**j)
    rhs=c(lo-1,lo-1)-c(hi,lo-1)-c(lo-1,hi)+c(hi,hi)
    assert lhs==rhs
print("PASS: exact TP leakage for AD/reset, first-exit identity (3 rational evaluations), boundary telescoping (3 windows)")
