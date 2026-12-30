"""All m >= M = 12 at once (types mono, dec, ch; statistics ides, ipk, ilpk): majorants for sum |E_l(c) x^l|, then the same inequalities.
majorants for one block of length l with |c|<=C, |x|<=r (they decrease in l for l>=12):
  ides : b_l = binom(C+l-1,l) r^l        peaks: b_l = z^l M, z=r/Rb, M=((1+Rb/2)/(1-Rb/2))^C, times g^j, g=1+Rb^2/4 (ch), or 1/sqrt(1-Rb^2/4) (mono, dec)
mono/dec: l = m, m+1, 2m, 2m+1, ...   ch: j copies, at most (m/2)^(j-1) clusters, l >= (j+1)m/2."""
import sys
from flint import arb, fmpq, ctx
from certify import Case, up
ctx.prec=96; PI=arb.pi(); q=lambda a,b=1: arb(fmpq(a,b)); M0=12
def T(kind,st,C,r,i):
    """sup over m>=12 of sum l^i |E_l(c)| r^l, l>=2"""
    if st=="ides":
        cache=[arb(1)]
        for l in range(400): cache.append(cache[-1]*(C+l)/(l+1)*r)
        b=lambda l,j: cache[l]*arb(l)**i; ratio=(C+12)/13*r*(arb(13)/12)**i
        rem=lambda l: b(l,1)*3/(1-(C+l)/(l+1)*r*(arb(l+1)/l)**i)
    else:
        Rb=(r+4)/3; assert Rb<2 and r<Rb; z=r/Rb; MM=((1+Rb/2)/(1-Rb/2))**C; g=1+Rb*Rb/4 if kind=="ch" else arb(1); f=arb(1) if kind=="ch" else 1/(1-Rb*Rb/4).sqrt()
        b=lambda l,j: MM*f*g**j*z**l*arb(l)**i; ratio=z*(arb(13)/12)**i
    assert ratio<1
    s=arb(0)
    if kind!="ch":
        for h in range(1,9): s+=b(12*h,0)+b(12*h+1,0)
        s+=b(108,0)/(1-ratio)
    else:
        prev=None
        for j in range(1,30):
            t=arb(6)**(j-1)*b(12 if j==1 else 6*(j+1),j); s+=t
            if j>=2:
                if prev is not None: assert t<prev*0.95
                prev=t
        # ratio of consecutive j-terms at m=12 is < 0.95 and does not increase; monotone in m: (m/2)^(j-1) b((j+1)m/2) decreases for m>=12
        l=arb(18); assert (1+1/arb(12))**1*ratio**(arb(3)/2)<1
        s+=prev*20
    return up(s)
class U(Case):
    def __init__(S,kind,st,rho,R):
        S.case=(kind,12,0,st); S.odd=st=="ides"; S.sig0=q(1,2) if st=="ilpk" else arb(0); S.rho,S.R=rho,R
        smax=q(3,100) if S.odd else arb(0); C=1/rho+smax; sh=1-smax*rho
        eta=T(kind,st,C,rho*R,0); S.mu=R*sh-1-eta; assert S.mu>0,(eta.str(4),)
        y1=q(21,20); e0=T(kind,st,C,rho*y1/sh,0); e1=T(kind,st,C,rho*y1/sh,1); assert e0<0.03 and e0+e1<0.6 and y1<R
        l0=-(1-e0).log(); S.s=arb(0,smax.abs_upper()); assert not S.odd or 2*l0/rho*q(11,10)<smax      # |s| = |l'(0)| by Cauchy on |eps|<=rho/1.1
        S.Lam=up(2*l0-sh.log()); S.lam=up(S.Lam/rho**2); S.a=up(-2*(1-e0-e1).log()); S.A0=arb(1)*(1-e0-e1); S.y0=arb(1); S.ymax=(1/(1-e0))/sh
        S.kind,S.st,S.C=kind,st,C
    def integer(S,k,n):
        """bounds: log(c x_k), log A_k in balls around 0"""
        st,kind=S.st,S.kind; c=k+S.sig0; C=abs(c)
        one=(st=="ilpk" and k==0 and kind!="mono") or (st=="ides" and ((k==1 and kind!="mono") or k==-1)) or (st=="ipk" and k==1 and kind=="ch")
        if one: return arb(0),arb(0),arb(0)
        if st=="ipk" and k==1:         # E_l = +- 2/2^l
            f=lambda r,i: up(sum((2*(r/2)**l*arb(l)**i for h in range(1,30) for l in(12*h,12*h+1)),arb(0))*2)
        else: f=lambda r,i: T(kind,st,C,r,i)
        for R in (q(29,20),q(7,5),q(27,20),q(13,10),q(5,4)):
            try: e=f(R/C,0)
            except AssertionError: continue
            mu=R-1-e
            if mu>0.05: break
        else: raise AssertionError(("circle",k))
        y1=q(21,20); e0=f(y1/C,0); e1=f(y1/C,1); assert e0<0.04 and e0+e1<0.7,(k,e0.str(3),e1.str(3))
        X=up(-(1-e0).log()); A=up(-(1-e0-e1).log()); return arb(0,X.abs_upper()),arb(0,A.abs_upper()),(X.exp()/R)**n/(mu*(-A).exp())
    def small(S,n,c1,kr,kl):
        L4=arb(4).log(); out=[]; sm=q(3,100) if S.odd else arb(0)
        for side,km in ((1,kr),(-1,kl)) if S.odd else ((1,kr),):
            k=km+1
            while not k+S.sig0-sm>c1:
                d=[S.integer(side*j,n) for j in(k-1,k,k+1)]; c=k+S.sig0
                gk=(c*c/((c-1)*(c+1))).log()+d[0][0]+d[2][0]-2*d[1][0]; assert gk>0,("g",k)
                r=n*gk+2*d[1][1]-d[0][1]-d[2][1]+2*(1-d[1][2]).log()-(1+d[0][2]).log()-(1+d[2][2]).log(); assert r>L4,("small",side*k,r.str(4)); out.append((side*k,round(float(r.lower() if hasattr(r,'lower') else r),2))); k+=1
        return out
if __name__=="__main__":
    for kind,st in(("mono","ides"),("ch","ides"),("mono","ipk"),("ch","ipk"),("mono","ilpk"),("dec","ilpk"),("ch","ilpk")):
        done=None
        for n in range(80,200,5):
            for rho,R in((q(1,2),q(7,5)),(q(9,20),q(7,5)),(q(2,5),q(7,5)),(q(1,2),q(3,2)),(q(1,2),q(13,10)),(q(9,20),q(3,2)),(q(11,20),q(8,5)),(q(3,5),q(8,5))):
                try:
                    S=U(kind,st,rho,R); S.large(n,S.mu); kr=2 if (kind,st)==("mono","ides") else 0 if st=="ilpk" and kind!="mono" else 1; sm=S.small(n,S.c1,kr,1); done=(n,rho,R,S,sm); break
                except AssertionError as e: err=e
            if done: break
        if done: n,rho,R,S,sm=done; print("OK m>=12",kind,st,"n0",n,"rho",rho.str(3),"R",R.str(3),"mu",S.mu.str(3),"Lam",S.Lam.str(3),"a",S.a.str(3),{k:float("%.4g"%float(v)) for k,v in S.info.items()},"small",sm,flush=True)
        else: print("FAIL",kind,st,err)
