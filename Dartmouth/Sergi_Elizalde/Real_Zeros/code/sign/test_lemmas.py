"""Independent numerical test of the middle region: exact polynomial P_n(c) (rational coefficients), Q(w) from its coefficients, S(u) as a series;
compares S = 2 Re sum e^{i pi sigma(2m+1)} Q(w_m) e^{sigma u}, the phase and the size of E(w)=Q(w) w^{n+1}/(n! a_0) and the other terms with the certified bounds.
usage: test_lemmas.py type,m,a,stat n B low other lam"""
import sys
from fractions import Fraction as Fr
from mpmath import mp, mpf, mpc, pi, exp, log, fac, arg, re, fsum
from families import betas
import finite
mp.dps=160
def Pcoef(case,n):
    """coefficients a_i of eps^i in F_n(eps)=[y^n] 1/(1-y-sum beta_l y^l) as mpf (exact beta)"""
    b={l:[mpf(v.numerator)/v.denominator for v in p] for l,p in betas(case,n).items()}; F=[[mpf(1)]]
    for k in range(1,n+1):
        r=[mpf(0)]*(k+1)
        for i,v in enumerate(F[k-1]): r[i]+=v
        for l,p in b.items():
            if l<=k:
                for i,v in enumerate(p):
                    if v:
                        for j,w in enumerate(F[k-l]): r[i+j]+=v*w
        F.append(r)
    return F[n]
def shift(a,n,s):      # P(c)=sum a_i c^(n-i), c=c'+s -> coefficients in c'
    from math import comb
    r=[mpf(0)]*(n+1)
    for i,v in enumerate(a):
        for t in range(n-i+1): r[i+t]+=v*comb(n-i,t)*s**t
    return r
if __name__=="__main__":
    f=sys.argv[1].split(","); case=(f[0],int(f[1]),int(f[2]),f[3]); n=int(sys.argv[2]); B,low,oth=[mpf(x) for x in sys.argv[3:6]]
    a=Pcoef(case,n); sg0=mpf(1)/2 if case[3]=="ilpk" else mpf(0)
    s=mpf(0)
    if case[3]=="ides": s=-(a[1]/a[0])/n*-1*-1; # P ~ a0 c^n (1 + a1/(a0 c)) ; centre: c = c'+s with zero coefficient of c'^(n-1) up to O(1/n): a1/a0 = -n s' 
    if case[3]=="ides": s=-(a[1]/a[0])/n
    a=shift(a,n,s); sig=sg0-s; T=finite.table(case,n); h=1 if case[3]=="ides" else 2
    a0=a[0]; nf=fac(n)
    Q=lambda w: fsum(a[i]*fac(n-i)/w**(n-i+1) for i in range(n+1))
    k0=0 if case[3]=="ilpk" else 1
    val=lambda k: mpf(T[k][n])/mpf(h)**n if k<len(T) and T[k] else P(k+sig)
    def P(c):
        r=mpf(0)
        for v in a: r=r*c+v
        return r
    mx=0; wa=0; wl=9; wo=0; ident=0; U=mpf(sys.argv[6] if len(sys.argv)>6 else 1.45)*mp.sqrt(n)
    print("centre s",mp.nstr(s,8),"P-values agree",all(abs(P(k+sig)/val(k)-1)<mpf(10)**-60 for k in range(max(k0,2),12)))
    for q in range(-12,13):
        u=U*q/12; w=[mpc(u,(2*m+1)*pi) for m in range(0,60)]; ph=lambda m: exp(mpc(0,pi*sig*(2*m+1)))
        E=Q(w[0])*w[0]**(n+1)/(nf*a0); others=fsum(abs(Q(z)) for z in w[1:])/abs(nf*a0/w[0]**(n+1))
        wa=max(wa,abs(arg(E))); wl=min(wl,abs(E)); wo=max(wo,others)
        if u>2:
            S1=mpf(0); k=k0
            while True:
                t=val(k)*exp(-(k+sig)*u); S1+=t if k%2==0 else -t
                if k>3*n/u+20 and t<mpf(10)**-150*abs(nf*a0/u**(n+1)): break
                k+=1
            S2=2*re(fsum(ph(m)*Q(w[m]) for m in range(60))); ident=max(ident,abs(S1-S2)/abs(nf*a0/w[0]**(n+1)))
    print(sys.argv[1],"n",n,"max|arg E| %.4f (bound B %.4f)  min|E| %.4f (bound %.4f)  others %.3e (bound %.3e)  identity error %.1e"%(wa,B,wl,low,wo,oth,ident))
