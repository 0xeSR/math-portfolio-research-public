"""Exact check for n <= N of one case: the polynomial M(t) = (1-t)^(n+1) sum_k p_n(k) t^k (exact integers) has only real zeros.
Signs of M at points t=-e^{-u} are certified with ball arithmetic and sign changes are counted.
ides: all zeros in (-inf,0).  ipk, ilpk: M is palindromic, so the sign changes in (-1,0) are counted; t=-1 is a zero if the degree is odd.
usage: finite.py N type,m,a,stat [...]"""
import sys, time
from math import log, pi, tan
from flint import fmpz_poly, fmpz_series, arb, arb_poly, ctx
import letters
def Dk(case,k,N):
    ty,m,a,st=case
    if ty!="ch": return letters.D((ty,m),"ides+" if st=="ides" else st,k,N)
    nl=k if st=="ides" else 2*k if st=="ipk" else 2*k+1; d=[0]*(N+1); d[0]=1
    if N>=1: d[1]=-nl
    nu=min(a,m-a); c={m:1}; j=1
    while c:
        J=2*j if st!="ilpk" else 2*j-1         # 2s
        L=max(c)
        if st=="ides":
            g=[0]*(L+1)
            top=k-1-j
            if top>=0:
                v=1
                for l in range(L+1): g[l]=v; v=v*(top+l+1)//(l+1)        # binom(top+l,l)
        else:
            g=[1,nl]
            for l in range(1,L): g.append((nl*g[l]+(l-1-J)*g[l-1])//(l+1))
        for l,v in c.items(): d[l]-=(-1)**j*v*g[l]
        e={}
        for l,v in c.items():
            for i in range(1,nu+1):
                if l+m-i<=N: e[l+m-i]=e.get(l+m-i,0)+v
        c=e; j+=1
    return d
def table(case,N):
    ctx.cap=N+1; K=N if case[3]=="ides" else N//2+1; T=[]
    for k in range(K+1):
        if k==0 and case[3]!="ilpk": T.append(None); continue
        s=1/fmpz_series(Dk(case,k,N),N+1); T.append([int(s[i]) for i in range(N+1)])
    return T
def poly(case,T,n):
    half=case[3]!="ides"; K=n//2+1 if half else n
    p=fmpz_poly([(T[k][n] if T[k] else 0) for k in range(K+1)]); om=fmpz_poly([1,-1])**(n+1)
    q=p*om; M=[int(q[i]) for i in range(K+1)]
    if half:         # palindromic: ipk: t^i <-> t^(n+1-i) ; ilpk: t^i <-> t^(n-i)
        D=n+1 if case[3]=="ipk" else n; F=[0]*(D+1)
        for i in range(D//2+1): F[i]=M[i]; F[D-i]=M[i]
        if 2*(D//2+1)-1<=D: assert D//2+1>K or M[D//2+1]==F[D//2+1] or D-(D//2+1)<0
        M=F
    return M
def check(case,T,n):
    M=poly(case,T,n); lo=min(i for i,v in enumerate(M) if v); hi=max(i for i,v in enumerate(M) if v); deg=hi-lo; M=M[lo:hi+1]
    if deg==0: return True
    half=case[3]!="ides"; sg=.5 if case[3]=="ilpk" else 0.
    f=lambda k: T[k][n] if k<len(T) and T[k] else 0
    u=set()
    for j in range(1,min(len(T)-1,int(1.2*n**.5)+3)):
        if f(j-1)>0 and f(j+1)>0: u.add((log(f(j+1))-log(f(j-1)))/2)
    if not half:       # left end: f*(k)=(-1)^n f(-k), from the reversed polynomial
        R=[0]*(n+2)
        for i,v in enumerate(M): R[n+1-lo-i]=v
        s=fmpz_poly(R); ctx.cap=int(1.2*n**.5)+5; ser=fmpz_series(R[:ctx.cap],ctx.cap)/fmpz_series([1,-1],ctx.cap)**(n+1); g=[int(ser[i]) for i in range(ctx.cap)]
        for j in range(1,len(g)-1):
            if g[j-1]>0 and g[j+1]>0: u.add(-(log(g[j+1])-log(g[j-1]))/2)
    for q in range(1,n+1):
        for h in (0.,):
            x=pi*(q+sg+h)/(n+1)
            if 0<x<pi: u.add(pi/tan(x))
    u=sorted(u,reverse=True)
    if half: u=[x for x in u if x>1e-9]
    need=deg//2 if half else deg
    for extra in range(3):
        ctx.prec=int(3.2*n)+120; P=arb_poly(M); s=[1 if M[0]>0 else -1]
        for x in u:
            v=P(-arb(-x).exp())
            if v>0: s.append(1)
            elif v<0: s.append(-1)
        if not half: s.append(1 if M[-1]*(-1)**deg>0 else -1)
        ch=sum(a!=b for a,b in zip(s,s[1:]))
        if ch>=need: break
        w=[u[0]+1.]+u+([u[-1]-1.] if not half else [0.]); u=sorted(set(u+[(a+b)/2 for a,b in zip(w,w[1:])]),reverse=True)     # refine
        if half: u=[x for x in u if x>1e-9]
    ctx.prec=53
    assert ch<=need; return ch==need
if __name__=="__main__":
    N=int(sys.argv[1])
    for a in sys.argv[2:]:
        f=a.split(","); case=(f[0],int(f[1]),int(f[2]),f[3]); t=time.time(); T=table(case,N); bad=[n for n in range(1,N+1) if not check(case,T,n)]
        print("finite",a,"n<=",N,"not certified:",bad,"%.0fs"%(time.time()-t),flush=True)
