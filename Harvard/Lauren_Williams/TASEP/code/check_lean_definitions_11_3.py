"""Literal Python copy of definitions in lean/DoubleSchubertPositivity.lean, compared with the other programs (standard library only).
(1) dS N tau (sums over sublists of cells, products of transpositions as functions) = double Schubert polynomials of verify.py, all tau in S_4 ;
(2) for every state with n = 4, 5, 6: the coordinates Aw with i >= 1 satisfy p + k <= n, the coordinates have p, k <= n - 1, and
    (number of coordinates in the K-spaces) and (b, lam, d, q, J) agree with a direct computation of the tower ;
(3) for n = 4, 5: eta_w * Fw, with Fw as in the Lean file, is the stationary weight psi_w of the Markov chain at random integers."""
import itertools, random, sys, os
from fractions import Fraction as Q
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import verify as vf
def cells(N): return [(i,j) for i in range(1,N) for j in range(N-i,0,-1)]
def dS(N,tau,x,u):                         # tau: dict on 1..N
    inv=sum(1 for a in range(1,N+1) for b in range(1,N+1) if a<b and tau[b]<tau[a]); t=Q(0); C=cells(N)
    for D in itertools.combinations(C,inv):
        f={a:a for a in range(1,N+1)}      # product s_k1 * s_k2 * ... as a composition of functions
        for a in reversed(D): k=a[0]+a[1]-1; f={y:(k+1 if z==k else k if z==k+1 else z) for y,z in f.items()}
        if f==tau:
            m=Q(1)
            for a in D: m*=x[a[0]]+u[a[1]]
            t+=m
    return t
random.seed(1); x={i:Q(random.randint(1,99)) for i in range(1,9)}; u={i:Q(random.randint(1,99)) for i in range(1,9)}
for t in itertools.permutations(range(1,5)): assert dS(4,dict(zip(range(1,5),t)),x,u)==vf.schubert(t,x,u),t
print('double Schubert polynomials agree for all of S_4')
def moves(w):
    n=len(w); w=list(w); r=[]
    for t in range(1,n-1):
        c=[]
        while w[t]!=t+1: c.append(t); w.append(w.pop(t))
        r=c+r
    return r
for n in (4,5,6):
    cnt=0
    for w in vf.states(n):
        r=[None]+moves(w); m=len(r)-1; I=range(1,m+1); b=lambda j:n-1-r[j]
        assert all(1<=r[j]<=n-2 for j in I) and all(r[i]>=r[j] for i in I for j in I if i<=j) and all(sum(r[j]==t for j in I)<=n-1-t for t in range(1,n))
        lam=lambda j:sum(1 for i in I if i+b(i)<j); d=lambda j:j-1-lam(j); q=lambda j:n-1-d(j); J=lambda p:sum(1 for j in I if p<=q(j))
        def InK(j,i,k): return j>=1 and ((1<=k<=b(j)+1) if i==0 else InK(lam(j),i-1,k))
        A=[(p,i,k) for p in range(1,n) for i in range(m+1) for k in range(1,n) if InK(J(p),i,k)]
        K=[set()]                              # direct: K^(j) = E + z K^(lam)
        for j in I: K.append({(0,k) for k in range(1,b(j)+2)}|{(i+1,k) for i,k in K[lam(j)]})
        assert {(i,k) for (_,i,k) in A}<=set().union(*K) and all({(i,k) for (p0,i,k) in A if p0==p}==K[J(p)] for p in range(1,n))
        assert all(p+k<=n for p,i,k in A if i>=1) and sum(J(p) for p in range(1,n))==sum(q(j) for j in I); cnt+=1
    print('n=%d: coordinate sets agree and only jump rates occur for all %d states'%(n,cnt))

from math import prod
def h(e,N,u):                              # sum over multisets of size e in 1..N
    return sum((prod((u[k] for k in s),start=Q(1)) for s in itertools.combinations_with_replacement(range(1,N+1),e)),Q(0))
def Fw(n,r,x,u):                           # the sum over the monomials of the integrand, with x already evaluated
    m=len(r)-1; I=range(1,m+1); b=lambda j:n-1-r[j]; lam=lambda j:sum(1 for i in I if i+b(i)<j); q=lambda j:n-1-(j-1-lam(j))
    P={(0,)*(m+1):Q(1)}                    # exponents of zeta_1..zeta_m
    def times(P,terms):
        R={}
        for e,c in P.items():
            for z,a in terms:
                f=list(e)
                if z: f[z]+=1
                f=tuple(f); R[f]=R.get(f,0)+c*a
        return R
    for j in I:
        for i in range(lam(j)+1,j): P=times(P,[(j,1),(i,-1)])
        for p in range(1,q(j)+1): P=times(P,[(0,x[p]),(j,1)])
    return sum((c*prod((h(e[j]-b(j),b(j)+1,u) if b(j)<=e[j] else Q(0) for j in I),start=Q(1)) for e,c in P.items()),Q(0))
for n in (4,5):
    random.seed(n); x={p:Q(random.randint(1,99)) for p in range(1,n+1)}; u={k:Q(random.randint(1,99)) for k in range(1,n+1)}; v={a:u[n+1-a] for a in range(1,n+1)}
    psi=vf.stationary(n,x,v)
    for w in vf.states(n): assert vf.eta(w,n,x,v)*Fw(n,[None]+moves(w),x,u)==psi[w],w
    print('n=%d: eta_w * Fw is the stationary weight for all %d states'%(n,len(psi)))
