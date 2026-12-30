"""Certified constants (ball arithmetic, python-flint) for one case: centre s, y0, A0, and for given rho, R, mu:
  (T) |D| >= mu for |eps|<=rho, |y|=R, with exactly one zero y(eps) in |y|<R ;  c = s + 1/eps, x = eps*y ;
  Lam >= |log(y(eps)/y0)|, a >= |log(A(eps)/A0)| for |eps|<=rho.
Then all inequalities of the sign method are checked for n = n0 (they are monotone in n), and the small integers k by roots of D_k.
usage: certify.py type,m,a,stat rho R mu n0"""
import sys, time
from fractions import Fraction as Fr
from flint import arb, acb, arb_poly, acb_poly, fmpq, ctx, arb_series
from families import betas
ctx.prec=96
Q=lambda f: arb(fmpq(f.numerator,f.denominator))
up=lambda x: arb(x.abs_upper()); lo=lambda x: arb(x.abs_lower())
PI=arb.pi()
def half_winding(p,r,Kp,m):
    """p real polynomial, |p|>=m (known) and |dp/dphi|<=Kp on |x|=r: True if the winding number of p on the circle is 1.
    Steps h with Kp*h < m, so the argument changes by less than pi/2 in each step."""
    N=int(float((Kp*PI*arb(5)/4/m).mid()))+4; w=arb(0); a=acb(p(r))
    for j in range(1,N+1):
        b=p(acb(0,PI*j/N).exp()*r) if j<N else acb(p(-r)); w+=(b/a).arg(); a=b
    return bool(abs(w/PI-1)<0.01)
class Case:
    marg=arb(0)                       # relative margin for the error T_k (patterns 2134..m), see certify_tr.py
    def Terr(S,n): return arb(0)      # bound for the error of (log f(J+1)-log f(J-1))/2 caused by T_k
    def __init__(S,case,L):
        S.case=case; ty,m,a,st=case; S.sig0=arb(1)/2 if st=="ilpk" else arb(0)
        b=betas(case,L); S.L=max(b); S.b=b
        # E_l(c)=c^l beta_l(1/c)
        S.E={l:arb_poly([Q(p[l-i]) if l-i<len(p) else arb(0) for i in range(l+1)]) for l,p in b.items()}
        S.E[1]=arb_poly([0,1]); S.ls=sorted(S.E)
        S.abs={l:arb_poly([up(v) for v in p.coeffs()]) for l,p in S.E.items()}
        S.b0={l:Q(p[0]) for l,p in b.items()}; S.b0[1]=arb(1); S.b1={l:Q(p[1]) if len(p)>1 else arb(0) for l,p in b.items()}
        S.centre()
    def tail0(S,r):       # sum_{l>L} |beta_l(0)| l^2 r^l : beta_l(0) = +- (number of clusters)/l!
        return S.tail(arb(0),r,0)[2]
    def tail(S,C,r,_=None):
        """bounds for sum_{l>L} |E_l(c)| r^(l-i) l^i (i=0,1,2) for |c|<=C (C = bound for the letter number, normalised), |x|<=r ; for C=0 at eps=0 (r = |y|)"""
        ty,m,a,st=S.case; L=S.L; L2=L+260
        if C.is_zero():   # eps = 0: clusters/l! ; clusters <= nu^(j-1)
            nu=1 if ty!="ch" else min(a,m-a); t=[arb(0)]*3; f=arb(1)
            for l in range(1,L2+1):
                f=f*r/l
                if l>L:
                    w=f*arb(nu)**(l//(m-nu) if ty=="ch" else 0)
                    for i in range(3): t[i]+=w*arb(l)**i/r**i
            assert t[0]<arb(1e-6); return [v*2+arb(1e-30) for v in t]
        # majorants.  mono, dec: coefficients of (1-x)^(-C) (ides), (1-x^2/4)^(-1/2) ((1+x/2)/(1-x/2))^C (peaks), and Cauchy on |x|=Rb.
        # ch: a cluster with j copies has l <= j(m-1)+1 and l-1 >= j(m-nu) ; sum over all j >= j1 = ceil(L/(m-1)).
        #   peaks: |g_{s,l}(C)| r^l <= z^l (1+Rb^2/4)^j M ;  ides: |binom(c+l-1-j,l)| <= C prod_{i<=l-1-j}(C+i) prod_{i<=j}(C+i)/l!
        #   <= C Rb^{-(l-1)} (1-Rb)^{-2(C+1)} / (l binom(l-1,j)),  1/binom(N,j) <= (N+1) t^j(1-t)^(N-j) (t=j/N) <= (N+1) exp(j psi(t1)/t1), t1=1/(m-nu)
        K=(arb(1) if st=="ides" else arb(2)); Rb=(r+K*arb(3))/4; z=r/Rb; assert z<1 and Rb<K
        out=[]
        if ty!="ch":
            M=(1-Rb)**(-C) if st=="ides" else ((1+Rb/2)/(1-Rb/2))**C/(1-Rb*Rb/4).sqrt(); add=[arb(0)]*3; N=6*L
            # the terms L < l <= 6L, l = 0,1 mod m, one by one
            if st=="ides":
                g=[arb(1)]
                for l in range(N): g.append(g[-1]*(C+l)/(l+1))
            else:            # f=(1-x^2/4)^(-1/2)((1+x/2)/(1-x/2))^C : (1-x^2/4) f' = (C + x/4) f
                g=[arb(1),C]
                for l in range(1,N): g.append((C*g[l]+(arb(1)/4+arb(l-1)/4)*g[l-1])/(l+1))
            rp=r**L
            for l in range(L+1,N+1):
                rp=rp*r
                if l%m<2:
                    for i in range(3): add[i]+=g[l]*rp*(arb(l)/r)**i
            for i in range(3):
                q=z*((arb(N)+2)/(N+1))**i; assert q<1
                out.append(up(add[i]+M*z**(N+1)*(arb(N+1)/r)**i/(1-q)))
            return out
        nu=min(a,m-a); s0=sum((z**(m-i) for i in range(1,nu+1)),arb(0)); add=[arb(0)]*3
        # the terms L < l <= 6L one by one
        if not hasattr(S,"cl"):
            S.cl={}; S.cache={}; c={(1,m):1}
            while c:
                S.cl.update(c); e={}
                for (j,l),v in c.items():
                    for i in range(1,nu+1):
                        if l+m-i<=6*S.L: e[j+1,l+m-i]=e.get((j+1,l+m-i),0)+v
                c=e
            S.J1=max(j for j,l in S.cl)
        N=6*S.L; key=(str(C.mid()),str(C.rad()))
        if st=="ides":
            P=[arb(1)]
            for i in range(1,N+1): P.append(P[-1]*(C+i))
            F=[arb(1)]
            for i in range(1,N+1): F.append(F[-1]*i)
            W=lambda j,l: C*P[l-1-j]*P[j]/F[l]
        else:
            if key not in S.cache:
                h=arb(1)/2; g0=[arb(1)]; gl=[arb(1)]
                # ((1+x/2)/(1-x/2))^C : (l+1) g_(l+1) = C g_l + (l-1)/4 g_(l-1)
                g0=[arb(1),C]
                for l in range(1,N): g0.append((C*g0[l]+arb(l-1)/4*g0[l-1])/(l+1))
                T=[g0]
                for j in range(1,S.J1+1): q=T[-1]; T.append([q[l]+(q[l-2]/4 if l>1 else 0) for l in range(N+1)])
                S.cache[key]=T
            T=S.cache[key]; W=lambda j,l: T[j][l]
        rp=[arb(1)]
        for l in range(N): rp.append(rp[-1]*r)
        for (j,l),v in S.cl.items():
            if l>L:
                w=v*W(j,l)*rp[l]
                for i in range(3): add[i]+=w*(arb(l)/r)**i
        L=N
        j1=(L+m-2)//(m-1)
        if st=="ides":
            t1=arb(1)/(m-nu); g=((t1*t1.log()+(1-t1)*(1-t1).log())/t1).exp(); M=C*Rb*(1-Rb)**(-2*(C+1))
        else: g=1+Rb*Rb/4; M=((1+Rb/2)/(1-Rb/2))**C
        for i in range(3):
            q=g*s0*(arb(j1+1)/j1)**i; assert q<1
            out.append(up(add[i]+M*z**m*g*(g*s0)**(j1-1)*(arb(j1*m)/r)**i/(1-q)))
        return out
    def centre(S):
        y=arb(1)
        for _ in range(60):
            D=1-sum((S.b0[l]*y**l for l in S.ls),arb(0)); Dy=-sum((S.b0[l]*l*y**(l-1) for l in S.ls),arb(0)); y=(y-D/Dy).mid()
        t=S.tail(arb(0),arb(2))      # radius 2
        D=abs(1-sum((S.b0[l]*y**l for l in S.ls),arb(0)))+t[0]; Dy=-sum((S.b0[l]*l*y**(l-1) for l in S.ls),arb(0))
        K2=sum((up(S.b0[l])*l*(l-1)*arb(1.4)**(l-2) for l in S.ls),arb(0))+t[2]
        dl=arb(2)**-60; assert lo(Dy)*dl>up(D)+K2*dl*dl/2+t[1]*dl,(D,Dy)
        S.y0=arb(y,dl.abs_upper()); S.Dy=-sum((S.b0[l]*l*S.y0**(l-1) for l in S.ls),arb(0))+arb(0,t[1].abs_upper())
        S.A0=-1/(S.y0*S.Dy)
        S.odd=S.case[3]=="ides"
        if S.odd:
            # tail of sum b1_l y^l for l>L: |b1_l| <= l^2/2 * b_l(0)
            De=-sum((S.b1[l]*S.y0**l for l in S.b1),arb(0))+arb(0,(t[2]*4).abs_upper()); S.s=-De/(S.y0*S.Dy)
        else: S.s=arb(0)
    def setup(S,rho,R):
        S.rho,S.R=rho,R; S.C=up(S.s)+1/rho; r=rho*R; S.r=r
        S.t=S.tail(S.C,r); Ab={l:S.abs[l](S.C) for l in S.ls}; dA={l:S.abs[l].derivative()(S.C) for l in S.ls}
        S.Kc=up(sum((dA[l]*r**l for l in S.ls),arb(0))); 
        S.Kx=up(sum((Ab[l]*l*r**l for l in S.ls),arb(0)))
        S.Ab,S.dA=Ab,dA
        # derivative with respect to c of the tail: Cauchy on |c| <= C+1
        S.Kc+=S.tail(S.C+1,r)[0]; S.Kx+=S.t[1]*r
        S.rz=rho*(R if R<S.y0*arb(3)/2 else S.y0*arb(3)/2); S.tz=S.tail(S.C,S.rz); S.tc=S.tail(S.C+1,S.rz)
    def poly(S,c): 
        co=[acb(0)]*(S.L+1); co[0]=acb(1)
        for l in S.ls: co[l]=-S.E[l](c)
        return acb_poly(co)
    def c_at(S,th): return S.s+(acb(0,th)).exp()/S.rho
    def torus(S,mu,N0=64):
        """|D|>=mu on the torus; theta in [0,pi] by symmetry, phi in [0,2pi)"""
        Kth=S.Kc/S.rho; Kph=S.Kx; n=0
        def strip(t0,t1,depth):
            nonlocal n
            tm=(t0+t1)/2; ht=(t1-t0)/2; p=S.poly(S.c_at(arb(tm)*PI)); et=Kth*PI*arb(ht)
            stack=[(i/64.,(i+1)/64.) for i in range(-64,64)]; 
            while stack:
                a,b=stack.pop(); x=(acb(0,arb((a+b)/2)*PI)).exp()*S.r; v=arb(p(x).abs_lower())-S.t[0]; n+=1
                if v-et<mu+arb(0.02)*mu: 
                    if not v>mu: raise ArithmeticError(("mu too large",tm,(a+b)/2,v))
                    if depth>14: raise ArithmeticError("depth")
                    m=(t0+t1)/2; strip(t0,m,depth+1); strip(m,t1,depth+1); return
                if not v-et-Kph*PI*arb((b-a)/2)>mu:
                    if b-a<1e-6: raise ArithmeticError("small")
                    stack+= [(a,(a+b)/2),((a+b)/2,b)]
        for i in range(N0): strip(i/N0,(i+1)/N0,0)
        # one zero in |y|<R for eps=rho ; no zero of eps -> D(eps,R) in |eps|<rho
        def wind(f,K):
            N=int(float((K*PI*arb(9)/4/mu).mid()))+8; w=arb(0); pr=f(arb(0)); assert arb(pr.abs_lower())>mu
            f0=pr
            for i in range(1,N+1):
                q=f(arb(2*i)/N*PI) if i<N else f0; w+=(q/pr).arg(); pr=q
            k=(w/(2*PI)).unique_fmpz(); return int(k)
        p=S.poly(acb(S.c_at(arb(0)))); w1=wind(lambda t: p(acb(0,t).exp()*S.r),Kph)
        w2=wind(lambda t: S.poly(S.c_at(t))(acb(0,-t).exp()*S.r),Kth+Kph)       # y = R fixed, eps = rho e^{-i t}
        assert w1==1 and w2==0,(w1,w2); return n
    def zeros(S,N=800):
        """enclosures of log(y/y0), log(A/A0) on |eps|=rho (theta in [0,pi], arcs are halved if necessary).
        By (T) the zero in |y|<R is unique, so every zero found there is y(eps)."""
        lam=arb(0); aa=arb(0); ymax=arb(0); yv=acb(S.y0.mid()); T=80
        for t in range(1,T+1):
            e=S.rho*t/T; p=S.poly(acb(S.s+1/e)); d=p.derivative(); x=yv*e
            for _ in range(6): x=acb((x-p(x)/d(x)).mid())
            yv=x/e
        Kxx0={l:S.Ab[l]*l*(l-1) for l in S.ls}; Kcx0={l:S.dA[l]*l for l in S.ls}; cnt=0
        stack=[(k/N,(k+1)/N) for k in range(N-1,-1,-1)]
        while stack:
            u,v0=stack.pop(); h=PI*arb((v0-u)/2)*arb(1.0000001); th=PI*arb((u+v0)/2); cnt+=1
            cc=S.c_at(th); cp=cc-S.s; p=S.poly(cc); d=p.derivative()
            for _ in range(6): x=acb((x-p(x)/d(x)).mid())
            v=up(abs(p(x)))+S.tz[0]; dx=d(x); g=lo(abs(dx))-S.tz[1]; xa=up(abs(x)); ok=g>0
            if ok:
                f=lambda K,e,r: sum((K[l]*r**(l-e) for l in S.ls if l>=e),arb(0))
                Kc=(f(S.dA,0,xa)+S.tc[0])/S.rho; dl=up((v+Kc*h)*arb(1.3)/g); r=xa+dl; ok=r<S.rz
            if ok:
                Kxx=f(Kxx0,2,r)+S.tz[2]; Kc=(f(S.dA,0,r)+S.tc[0])/S.rho; Kcx=(f(Kcx0,1,r)+S.tc[1])/S.rho
                rel=dl/lo(abs(x)); rd=(Kxx*dl+Kcx*h)/g
                ok=bool(g*dl>v+Kc*h+Kxx*dl*dl/2 and rel<0.02 and rd<0.05)
            if not ok:
                if v0-u<1e-7: raise ArithmeticError("zero")
                m=(u+v0)/2; stack+=[(m,v0),(u,m)]; continue
            lam=lam.max(up(abs((x*cp/S.y0).log()))-(1-rel).log()+h); ymax=ymax.max(r/S.rho)
            aa=aa.max(up(abs((-1/(x*dx)/S.A0).log()))-(1-rel).log()-(1-rd).log())
        S.Lam,S.a,S.ymax=up(lam),up(aa),up(ymax); S.lam=up(S.Lam/S.rho**2)
        assert S.ymax<S.R and S.Lam<1 and S.a<1.5; return cnt
    # ---------- inequalities for n >= n0
    def large(S,n,mu,verbose=True):
        rho,R,lam,Lam,a=S.rho,S.R,S.lam,S.Lam,S.a; th1=arb(3)/4; x2=arb(13)/20; sn=arb(n).sqrt(); L4=arb(4).log()
        e=(S.ymax/R)**n/(mu*S.A0*(-a).exp()); assert e<0.3,"e"
        an=up(a-2*(1-e).log())
        def g(c):        # r_k >= n g(c)
            z=c-1; q=1/(rho*z); assert q<1; H=2*(3-3*q+q*q)/(1-q)**3
            return (1-S.marg)/c**2-lam*H/z**4-2*(an+S.marg)/(n*rho*z**3*(1-q)**3)-4*S.marg/n/c**2
        eta=lambda c: 1-c*c*g(c)
        # c1: n g(c)>log 4 on [c1,c2], eta(c2) small, (1-eta)/th1^2 > log 4 afterwards
        c2=1/rho+1.05
        while not (1/(rho*(c2-1))<1 and (1-eta(c2))/th1**2>L4): c2+=0.05
        c=c2; st=arb(1)/50
        while c-st>1/rho+1.02 and (1-eta(c-st))/c**2*n>L4: c-=st
        S.c1=c; S.c2=c2; assert c2<th1*sn-1,"c2"
        cJ=th1*sn-1; z=cJ-1; q=1/(rho*z); assert q<1
        dlt=n*lam*(2-q)/(1-q)**2/z**3+an/(rho*z*z*(1-q)**2)+S.marg*(n/cJ**2+1)
        U=arb(n)/2*((cJ+1)/(cJ-1)).log()+dlt; W0=(U*U+PI*PI).sqrt(); om=up(W0/sn)
        q=om/(rho*x2*sn); assert q<1 and arb(1.35)*q<=1 and 1/rho**2>2*lam
        B=PI*lam*om*(2-q)/((1-q)**2*x2**2*sn)+PI*an/(rho*x2*n*(1-q)**2); assert B<PI/2,"B"
        low=B.cos()*(-lam*om**2/x2**2-an*q).exp()/2
        h0=Lam.exp()/rho; Cn=an.exp(); fac=arb(n+1).gamma()
        v0=(h0*W0)**n/fac; X=x2*n; v1=(-X).exp()*X**n*(lam*om**2/x2**2).exp()/fac
        V=Cn*((1+X)*v0+X*v1)
        s=(n+2)*V+n*(arb(1.35)**-n)*Cn*(arb(1.8225)*lam*om**2/x2**2).exp()+Cn*v0*W0*(arb(n).log()+arb(2.2))
        ex=arb(2.8225).log()/arb(1.8225)*2*PI**2/om**2-4*PI**2*lam/(n*x2**2); assert ex>1
        s+=Cn*(lam*om**2/x2**2-2*ex).exp()/(1-(-4*ex).exp())
        assert low-V>s,("middle",low.str(4),s.str(4)); S.slack=low-V-s
        # phase at u_J
        ct=th1*sn; up1=PI*ct*(1+ct*dlt)/(n-ct*dlt); gg=n/(3*cJ**2-3)+cJ*dlt
        dn=PI*ct*(n/(3*cJ**2-3)+ct*dlt)/n+(n+1)*PI**3/(3*(n/ct-dlt)**3)
        S.ph0=up1.max(dn); ph=S.ph0+B+(PI/2)*V/low; assert ph<PI,("phase",ph.str(4))
        # everything decreases for larger n
        assert h0*om*arb(2.72)*(1+arb(3)/n)/sn<0.95 and n>40
        S.info=dict(om=om,B=B,low=low,other=s,phase=ph,c1=S.c1,c2=S.c2); return True
    def integer(S,k,n):
        """x_k, A_k, relative error at n, for letters k (k<0: left end)"""
        c=k+S.sig0; C=abs(c); sg=1 if k>0 or c>0 else -1
        ty,st=S.case[0],S.case[3]
        if (st=="ilpk" and k==0 and ty!="mono") or (st=="ides" and ((k==1 and ty!="mono") or (k==-1 and ty!="dec"))):
            assert all(S.E[l](c).contains(0) for l in S.ls if l>1); return 1/C,arb(1),arb(0)      # one letter: no word contains the pattern
        if S.case[:2]==("mono",3) and st=="ides" and k==2:
            return arb(1),arb(5),arb(0)     # 1/D = (1+x+x^2)^2/(1-x^2), so p_n(2) is 5 (n even) or 4 (n odd) for n>=3; used only as upper bound for f(k-1), k=3
        co=[arb(0)]*(S.L+1); co[0]=arb(1)
        for l in S.ls: co[l]=-S.E[l](c)*sg**l
        p=arb_poly(co); d=p.derivative(); K=arb(1) if S.case[3]=="ides" else arb(2)
        best=None
        for i in range(22,60,2):       # circle |x| = r
            r=arb(i)/(20*C)
            if not r<K*arb(0.9): break
            try: t=S.tail(C,r)
            except AssertionError: break
            Kp=sum((up(co[l])*l*r**l for l in S.ls),arb(0)); N=256
            pts=[p(acb(0,PI*(2*j+1)/N).exp()*r) for j in range(N//2)]
            m=min((arb(v.abs_lower()) for v in pts),key=lambda v: float(v))-t[0]
            if not m>0: continue
            # refine
            def rec(a,b,dep):
                v=arb(p(acb(0,PI*arb((a+b)/2)).exp()*r).abs_lower())-t[0]
                if v-Kp*PI*arb((b-a)/2)>m*0.9: return
                if dep>20: raise ArithmeticError("circle")
                rec(a,(a+b)/2,dep+1); rec((a+b)/2,b,dep+1)
            if best is None or float(m*r**n)>float(best[0]*best[1]**n): cand=(m*arb(0.9),r,t)
            else: continue
            try: rec(0.,1.,0)
            except ArithmeticError: continue
            if half_winding(p,r,Kp,m*arb(0.9)): best=cand
        assert best,("no circle",k); mu,r,t=best
        x=arb(1)/C
        for _ in range(60): x=(x-p(x)/d(x)).mid()
        r1=x*arb(1.02); assert r1<r; t=S.tail(C,r1)
        v=abs(p(x))+t[0]; g=lo(abs(d(x)))-t[1]; dl=up(v*2/g); K2=sum((up(co[l])*l*(l-1)*(x+dl)**(l-2) for l in S.ls if l>1),arb(0))+t[2]
        assert g*dl>v+K2*dl*dl/2 and x+dl<r1 and d(x)<0,(k,x.str(5),r.str(5),v.str(3),g.str(3),dl.str(3),K2.str(3),[a.str(3) for a in t])
        X=arb(x,dl.abs_upper()); A=-1/(X*(d(x)+arb(0,(K2*dl+t[1]).abs_upper()))); assert A>0
        return X,A,(X/r)**n/(mu*A)
    def small(S,n,c1,kmin_r,kmin_l):
        """r_k > log 4 for all n'>=n and kmin<k<c1 - sigma"""
        th1=arb(3)/4; out=[]; L4=arb(4).log(); sg=S.sig0-S.s      # centred c = k + sg
        sides=[(1,kmin_r,sg)]+([(-1,kmin_l,-sg)] if S.odd else [])
        for side,kmin,sh in sides:
            dat={}; k=kmin+1
            while not (k+sh)>c1:
                for j in (k-1,k,k+1):
                    if j not in dat: dat[j]=S.integer(side*j,n)
                (x0,A0,e0),(x1,A1,e1),(x2,A2,e2)=dat[k-1],dat[k],dat[k+1]
                gk=(x0*x2/x1**2).log(); assert gk>0 and max(float(e0),float(e1),float(e2))<0.5,("small",side*k,gk.str(4),e0.str(3),e1.str(3),e2.str(3))
                r=n*gk+(A1**2/(A0*A2)).log()+2*(1-e1).log()-(1+e0).log()-(1+e2).log()
                assert r>L4,("small",side*k,r.str(5)); out.append((side*k,float(r))); k+=1
        return out
def certify(case,rho,R,mu,n0,L=60,kmin=(1,1),verbose=True):
    t=time.time(); q=lambda v: arb(fmpq(int(round(float(v)*10000)),10000)); rho,R,mu=q(rho),q(R),q(mu)
    S=Case(case,L); S.setup(rho,R); S.pts=S.torus(mu); S.arcs=S.zeros(); S.large(n0,mu); S.sm=S.small(n0,S.c1,*kmin); S.time=time.time()-t
    if verbose:
        f=lambda v: "%.4g"%float(v)
        print("OK",",".join(map(str,case)),"n0",n0,"rho",f(rho),"R",f(R),"mu",f(mu),"y0",f(S.y0),"s",f(S.s),"A0",f(S.A0),"Lam",f(S.Lam),"a",f(S.a),{k:f(v) for k,v in S.info.items()},"small",[(k,round(v,1)) for k,v in S.sm],"pts",S.pts,S.arcs,"%.0fs"%S.time,flush=True)
    return S
if __name__=="__main__":
    f=sys.argv[1].split(","); case=(f[0],int(f[1]),int(f[2]),f[3]); kr=2 if (f[0],f[3])==("mono","ides") else 1 if (f[0],f[3])==("mono","ilpk") else 1 if f[3]!="ilpk" else 0
    certify(case,sys.argv[2],sys.argv[3],sys.argv[4],int(sys.argv[5]),int(sys.argv[6]) if len(sys.argv)>6 else 60,(kr,1))
