"""2134..m and 12..(m-2)m(m-1), all m >= 12 at once.  Base function: exact cluster with one copy, second Taylor polynomial for j>=2.
All majorants are evaluated at m=12; going from m to m+1 multiplies each term by factors < 1 (see the text), which is asserted here for m=12."""
import sys
from flint import arb, ctx
from certify import Case, up
from certify_tr import Tr, q
PI=arb.pi(); K=q(13,20)
class UT(Tr):
    def __init__(S,st,rho,R):
        S.case=("tr",12,0,st); S.m=12; S.J=1; S.J2=61; S.odd=st=="ides"; S.sig0=q(1,2) if st=="ilpk" else arb(0); S.rho,S.R=rho,R
        S.cj={}; c=arb(1); f=arb(1); l=1
        for j in range(1,S.J2+1):
            if j>1: c*=(j-1)*11+1
            for i in range(11): l+=1; f*=l
            S.cj[j]=c/f
        smax=q(3,100) if S.odd else arb(0); sh=1-smax*rho; u=rho/sh
        def eta(y,i):          # one copy + Taylor part, |eps_c|<=u, |y_c|<=y
            p=arb(1)
            for a in range(12): p*=(1+(a+K)*u)*y/(a+1)
            assert (1+(12+K)*u)*y/13*q(13,12)**i<1
            return up(p*arb(12)**i+S.tail(1/u,y*u)[i]*(y*u)**i)
        e2=eta(R*(1+smax*rho),0); S.mu=R*sh-1-e2; S.Kx=R*(1+smax*rho)+e2; assert S.mu>0,S.mu.str(4)      # |D| <= 1+Kx on |y|<=R
        y1=q(21,20); e0=eta(y1/sh,0); e1=eta(y1/sh,1); assert e0<0.03 and e0+e1<0.6 and y1<R
        l0=-(1-e0).log(); S.s=arb(0,smax.abs_upper()); assert not S.odd or 2*l0/rho*q(11,10)<smax
        S.Lam=up(2*l0-sh.log()); S.lam=up(S.Lam/rho**2); S.a=up(-2*(1-e0-e1).log()); S.A0=arb(1)*(1-e0-e1); S.y0=arb(1); S.ymax=(1/(1-e0))/sh
        # y0 = 1+O(1/m!) : relative error e00 of y0, used with a factor in lpre
        S.y0=arb(1,up(2*S.cj[1]).abs_upper())
    def integer(S,k,n):
        st=S.case[3]; c=abs(k+S.sig0)
        if (st=="ilpk" and k==0) or (st=="ides" and abs(k)==1): return arb(0),arb(0),arb(0)
        N=arb(abs(k) if st=="ides" else 2*k if st=="ipk" else 2*k+1); f=lambda R,i: S.maj(N,R,0,i)
        for R in (q(14,10),q(13,10),q(5,4),q(6,5),q(23,20)):
            try: e=f(R,0)
            except AssertionError: continue
            mu=R-1-e
            if mu>0.03: break
        else: raise AssertionError(("circle",k))
        y1=q(51,50); e0=f(y1,0); e1=f(y1,1); assert e0<0.019 and e0+e1<0.7,(k,e0.str(3),e1.str(3))
        X=up(-(1-e0).log()); A=up(-(1-e0-e1).log()); return arb(0,X.abs_upper()),arb(0,A.abs_upper()),(X.exp()/R)**n/(mu*(-A).exp())
    def small(S,n,c1,kr,kl):
        L4=arb(4).log(); out=[]; sm=q(3,100) if S.odd else arb(0)
        for side,km in ((1,kr),(-1,kl)) if S.odd else ((1,kr),):
            k=km+1
            while not k+S.sig0-sm>c1:
                d=[S.integer(side*j,n) for j in(k-1,k,k+1)]; c=k+S.sig0
                gk=(c*c/((c-1)*(c+1))).log()+d[0][0]+d[2][0]-2*d[1][0]; assert gk>0,("g",k)
                r=n*gk+2*d[1][1]-d[0][1]-d[2][1]+2*(1-d[1][2]).log()-(1+d[0][2]).log()-(1+d[2][2]).log(); assert r>L4,("small",side*k,r.str(4)); out.append((side*k,round(float(r.lower()),2))); k+=1
        return out
if __name__=="__main__":
    for st in("ides","ipk","ilpk"):
        done=None; err=None
        for n in range(120,400,8):
            for rho,R in((q(2,5),q(27,20)),(q(2,5),q(7,5)),(q(2,5),q(13,10)),(q(7,20),q(7,5)),(q(3,10),q(3,2))):
                try:
                    S=UT(st,rho,R); S.xi0,S.xi1=q(52,10),arb(1); S.large(n,S.mu,None); sm=S.small(n,S.c1,0 if st=="ilpk" else 1,1); done=(n,rho,R,S,sm); break
                except AssertionError as e:
                    import traceback; err=(n,rho.str(3),e if str(e) else traceback.extract_tb(e.__traceback__)[-1].line)
            if done: break
        if done: n,rho,R,S,sm=done; print("OK tr,tl m>=12",st,"n0",n,"rho",rho.str(3),"R",R.str(3),"mu",S.mu.str(3),"Lam",S.Lam.str(3),"a",S.a.str(3),{k:float("%.4g"%float(v)) for k,v in S.info.items()},"small",sm,flush=True)
        else: print("FAIL",st,err)
