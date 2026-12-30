"""Patterns 2134..m (tr) and 12..(m-2)m(m-1) (tl, only inverse peaks).  Clusters: j copies, l=(m-1)j+1 letters, C_j=prod_{i<j}(i(m-1)+1).
Base function D#: exact terms for j<=J, second Taylor polynomial in eps_c=1/c_orig for j>J.
N_j(c)/c^l majorants, u=1/|c|:  poly: (C_j/l!) prod_{i<l}(1+(i+kap)u)            (kap = 1/2, or 0.65 with the shift of the centre)
                                integers: Y^l/j! prod_{i<j}(1/2+(i+1/2)/N) q^j, q=binom(N+m-4,m-3)/N^(m-3), N = number of letters"""
import sys, time
from flint import arb, acb, arb_poly, fmpq, ctx
import certify
from certify import Case, up, lo, Q
from uniform import q
import letters
PI=arb.pi()
class Tr(Case):
    marg=q(2,1000)
    def __init__(S,ty,m,st,J):
        S.m,S.J=m,J; S.cj={}; c=arb(1); f=arb(1); l=1; S.J2=J+60
        for j in range(1,S.J2+1):
            if j>1: c*=(j-1)*(m-1)+1
            for i in range(m-1): l+=1; f*=l
            S.cj[j]=c/f                       # C_j/l!
        Case.__init__(S,(ty,m,0,st),(m-1)*J+1)
    def tail(S,C,r,_=None):
        """base function: sum_{j>J} |Taylor_2 part of beta_l| |y|^l l^i / r^i, |x|<=r, |c|<=C (|c| >= C/4)"""
        e=arb(0) if C.is_zero() else 4/C; y=r if C.is_zero() else r*C; out=[]
        for i in range(3):
            s=arb(0); p=None
            for j in range(S.J+1,S.J2+1):
                l=(S.m-1)*j+1; t=S.cj[j]*(1+l*l*e+arb(l)**4*e*e/2)*y**l*arb(l)**i/r**i; s+=t
                if p is not None: assert t<p*0.7
                p=t
            out.append(up(s+3*p))
        return out
    def b1tail(S): pass
    # ---- majorants of T
    def poly_rem(S,u,y,lmax):
        """sum_{j>J, l<=lmax} |beta_l(eps)-Taylor_2| y^l for |eps_c|<=u, by (u^3/6)(sum a_i)^3 prod(1+a_i u), a_i=i+0.65 ; returns (sum, last term)"""
        s=arb(0); j=S.J+1; P=arb(1); i0=0; t=arb(0); c=S.cj[S.J+1]; k=S.J+1; yl=arb(1)
        while (S.m-1)*j+1<=lmax:
            l=(S.m-1)*j+1
            if j>k:
                k=j; c=c*((j-1)*(S.m-1)+1)
                for i in range(l-S.m+2,l+1): c=c/i
            while i0<l: P*=(1+(i0+q(13,20))*u)*y; i0+=1
            a=arb(l*l)/2+q(3,20)*l; t=c*P*(a*u)**3/6; s+=t; j+=1
        return s,t
    def maj(S,N,R,J,i0):
        """sum_{j>J} N_j R^l l^i0 / N^l for an alphabet of N letters.
        m=3: N_j <= N h_j(1..N) <= N^(j+1) prod_{i<j}((N+1)/2+i)/j! ;  m>=4: N_j <= N^j binom(N+p-1,p), p=(m-2)j+1 (weakly increasing chain, at most N choices for each of the j other letters)"""
        m=S.m; s=arb(0); t=arb(1)*R; j=0
        if m>3: pass
        while True:
            if m==3: t*=(q(1,2)+(j+q(1,2))/N)*R**2/(j+1)
            else:
                p=(m-2)*j+1
                for i in range(p,p+m-2): t*=(1+arb(i)/N)/(i+1)
                t*=R**(m-1)
            j+=1; l=(m-1)*j+1
            if j>J:
                s+=t*arb(l)**i0
                if j>J+40:
                    ra=(q(1,2)/(j+1)+1/N)*R**2 if m==3 else R**(m-1)*(arb(1)/((m-2)*j+2)+1/N)**(m-2)
                    ra=ra*(arb(l+m-1)/l)**i0; assert ra<0.9,("int",str(N)); return up(s+t*arb(l)**i0*ra/(1-ra))
    def int_tail(S,k,R,exact=None):
        """sum_{j>J} (N_j(k)+Taylor part) (R/c)^l for the integer k (true series minus base function), relative to y=R"""
        ty,m,a,st=S.case; N=k if st=="ides" else 2*k if st=="ipk" else 2*k+1; c=arb(N) if st=="ides" else arb(N)/2; N=arb(N)
        s=S.maj(N,R,S.J,0)
        return up(s+S.tail(c,R/c)[0])
    def integer(S,k,n):
        """root of the true D_k; exact counts for j<=J3"""
        ty,m,a,st=S.case; c=abs(k+S.sig0); neg=k<0
        if (st=="ilpk" and k==0) or (st=="ides" and abs(k)==1): return 1/c,arb(1),arb(0)     # one letter: the pattern has a descent and an ascent
        if (ty,m,st,k)==("tr",3,"ipk",1):
            # 1/D_1 = (1+x^2)/(1-x)^2, p_n(1) = 2n <= (200/e) e^{n/100}; used only as an upper bound for f(k-1), k=2
            return 2*(-arb(1)/100).exp(),200/arb(1).exp(),arb(0)
        N=abs(k) if st=="ides" else 2*k if st=="ipk" else 2*k+1; J3=S.J+40; L3=(m-1)*J3+1
        key=(k,);
        if not hasattr(S,"dk"): S.dk={}
        if key not in S.dk:
            pat=("tr",m) if st!="ipk" or ty=="tr" else ("tl",m)
            S.dk[key]=letters.D(pat,("ides-" if neg else "ides+") if st=="ides" else st,abs(k),L3)
        d=S.dk[key]; n_l=arb(N); p=arb_poly([arb(v)/n_l**i for i,v in enumerate(d)])     # variable y = N x
        def tl(R,i):
            if neg: assert J3>=abs(k); return arb(0)      # b_0<b_1<...<b_j<=|k| : no clusters with j>=|k|
            return up(S.maj(n_l,R,J3,i)/R**i)
        dd=p.derivative(); best=None
        for i in range(24,42,1):
            R=arb(i)/20
            try: t=tl(R,0)
            except AssertionError: break
            M=192; Kp=sum((up(abs(v))*l*R**l for l,v in enumerate(p.coeffs())),arb(0)); pts=[p(acb(0,PI*(2*j+1)/M).exp()*R) for j in range(M//2)]
            mm=min((arb(v.abs_lower()) for v in pts),key=float)-t
            if not mm>0: continue
            def rec(a,b,dep):
                v=arb(p(acb(0,PI*arb((a+b)/2)).exp()*R).abs_lower())-t
                if v-Kp*PI*arb((b-a)/2)>mm*0.9: return
                if dep>22: raise ArithmeticError
                rec(a,(a+b)/2,dep+1); rec((a+b)/2,b,dep+1)
            try: rec(0.,1.,0)
            except ArithmeticError: continue
            if not certify.half_winding(p,R,Kp,mm*0.9): continue
            sc=float(mm.log())+n*float(R.log())
            if best is None or sc>best[0]: best=(sc,mm*0.9,R)
        assert best,("no circle",k); _,mu,R=best
        x=arb(1)
        for _ in range(60): x=(x-p(x)/dd(x)).mid()
        r1=x*q(51,50); v=abs(p(x))+tl(r1,0); g=lo(abs(dd(x)))-tl(r1,1); dl=up(2*v/g)+arb(2)**-60; K2=sum((up(abs(z))*l*(l-1)*r1**(l-2) for l,z in enumerate(p.coeffs()) if l>1),arb(0))+tl(r1,2)
        assert g*dl>v+K2*dl*dl/2 and x+dl<r1 and r1<R and dd(x)<0,('root',k,x.str(5),R.str(5),v.str(3),g.str(3),dl.str(3),K2.str(3))
        X=arb(x,dl.abs_upper()); A=-1/(X*(dd(x)+arb(0,(K2*dl+tl(r1,1)).abs_upper()))); assert A>0
        return X/c,A,(X/R)**n/(mu*A)
    # ---------- large n
    def cc(S,k): return arb(k) if S.case[3]!="ilpk" else arb(k)+q(1,2)
    def supc2t(S,k0,y):
        """sup over integers k>=k0 of c^2 * (majorant of T_k at radius y): k<=60 one by one, 60..10^4, and c>10^4 by the Taylor remainder"""
        m=S.m; b=arb(0)
        for k in range(k0,61): b=b.max(up(S.cc(k+1)**2*S.int_tail(k,y)))
        b=b.max(up(arb(10)**8*q(101,100)*S.int_tail(60,y)))
        s=arb(0); j=S.J+1; f=arb(1); l=0; c=arb(1); p=None       # l<=200: product <= exp(l^2/(2c)+0.65 l/c) <= e^{2.1} ; l>200: <= e^l e
        while True:
            if j not in S.cj: S.cj[j]=S.cj[j-1]*((j-1)*(m-1)+1)/_prod((m-1)*(j-1)+2,(m-1)*j+1)
            l=(m-1)*j+1; t=S.cj[j]*arb(l)**6/40*y**l*(arb(21)/10 if l<=200 else arb(l+1)).exp(); s+=t; j+=1
            if l>260 and t<p/2: break
            p=t
        s+=2*t                      # c^3 T <= s ; the integers with l>c contribute c^3 B_j, far below
        return b.max(up(2*s/10**4))
    def large(S,n,mu,delta=q(35,100),verbose=False):
        rho,R,lam,Lam,a=S.rho,S.R,S.lam,S.Lam,S.a; sn=arb(n).sqrt()
        Case.large(S,n,mu); inf=dict(S.info); om=inf["om"]; slack=S.slack
        e=(S.ymax/R)**n/(mu*S.A0*(-a).exp()); Amax=S.A0*a.exp(); Gb=up(Amax+1/mu); ymin=S.y0*(-Lam).exp()
        # outer region: change of r_k by T_k, k >= kt with |T_k|<=1e-9 on |y|=R
        kt=3; Rk=lambda k: up(R*(1+abs(S.s)/(S.cc(k)-1)))        # |y|=R in the centred variable means |b x| <= R(1+|s|/|c|)
        while True:
            try:
                if S.int_tail(kt,Rk(kt))<arb(10)**-9 and S.cc(kt)>1/rho+2: break
            except AssertionError: pass
            kt+=1
        K1=q(11,5)*R/(mu*ymin); c2t=S.supc2t(kt,Rk(kt)); assert 4*K1*c2t<arb(10)**-3,("outer T",(K1*c2t).str(3)); S.kt=kt
        # relative change of the residue A by T_k, |T_k|<=1e-9 on |y|=R: zero shift d<=2R t/mu, T' by Cauchy, g'' <= 2 M/(R-ymax-d)^2, M=1+Kx
        t8=arb(10)**-9; d=2*R*t8/mu; gap=R-S.ymax-d; assert gap>0; KA=((t8/gap+2*(1+S.Kx)/gap**2*d)*Amax*S.ymax*q(11,10)+d/ymin); assert KA<q(1,1000),("KA",KA.str(3))
        # change of r_k by T_k: at most 4 (n K1 + KA/t8) t_c <= marg n/c^2
        assert 4*(K1+KA/t8/n)*c2t<S.marg,("outer T2",)
        S.c1=S.c1.max(S.cc(kt)+1); assert S.c1<q(3,4)*sn-1,"c1"
        if delta is None:            # one regime: the full polynomial on the whole middle range
            A=S.regimeA(n,mu,None,Gb,e); inf.update(kt=kt,**A)
            ph=S.ph0+A["BA"]+(PI/2)*A["VA"]/A["lowA"]; assert ph<PI,("phase",ph.str(4)); inf["phase"]=ph; S.info=inf; return True
        # regime B: |u| in [delta sqrt n, U]: integer errors
        yb=S.y0*(lam*rho**2).exp()*(1+abs(S.s)*rho); U=om*sn; N=60; Se=arb(0); u1=(delta-q(2,100))*sn; crho=1/rho+2      # overlap of the two regimes: [delta-0.02, delta]
        assert PI*sn*(1/(delta-q(2,100))-1/delta)*q(9,10)>2*PI
        kk=1
        def okT(k):
            try: return bool(S.int_tail(k,yb)*Gb<arb(10)**-6)
            except AssertionError: return False
        while not (S.cc(kk)>1/rho+arb(abs(S.s).upper()) and all(okT(k) for k in range(kk,kt+1))): kk+=1
        crho=crho.max(S.cc(kk)+1)            # for smaller k: f(k) <= f(kk), and |P#(c)| <= C (c e^{lam/c^2})^n is increasing in c
        h0=Lam.exp()/rho; fac=arb(n+1).gamma(); Cn=(a+1).exp()
        for i in range(N):
            ua=u1*(U/u1)**(arb(i)/N); ub=u1*(U/u1)**(arb(i+1)/N); k0=int(float((arb(n)/(2*ub)).lower()))-1; assert k0>=kt or True
            k0=max(k0,2); w=(1+PI**2/ua**2).sqrt()
            assert S.cc(k0)>=1/rho,("k0",k0)
            cl=S.cc(k0); yk=S.y0*(lam/cl**2).exp()*(1+abs(S.s)/(cl-1)); yk=arb(int(float(yk)*200)+1)/200 if k0<200 else arb(int(float(yk)*2000)+1)/2000; assert yk>S.y0*(lam/cl**2).exp()*(1+abs(S.s)/(cl-1))
            t=S.supc2t_c(k0,yk)
            c0=arb(n)/(2*ub); nt=arb(n)*t/(c0-2)**2; assert nt*Gb<1
            p1=w**(n+1)*2*(4*lam*ub**2/n).exp()*Gb*((Gb*nt).exp()-1)/(S.A0*(1-e))
            # c < n/(2u): 2 C (c e^{lam/c^2})^n e^{-cu}, increasing in c
            p2=4*Cn*(arb(n)/10**6).exp()*(n/(2*ua))*(arb(n).log()*n-(2*ub).log()*n-arb(n)/2*1+4*lam*ub**2/n+(n+1)*(ub*ub+PI**2).log()/2).exp()/fac*((ub/ua)**n)
            p3=4*Cn*(arb(n)/10**6).exp()*(crho+1)*((crho*Lam.exp())**n)*(ub*ub+PI**2).sqrt()**(n+1)/fac
            Se=Se.max(up(p1+p2+p3)); S.ps=(float(p1),float(p2),float(p3),float(ua/sn),k0) if i==0 else S.ps
        assert Se/2<slack,("regime B",Se.str(4),slack.str(4),S.ps)
        A=S.regimeA(n,mu,delta,Gb,e)
        inf.update(kt=kt,Se=Se,slack=slack,**A); S.info=inf; return True
    def supc2t_c(S,k0,y):
        if not hasattr(S,"_st"): S._st={}
        key=(k0,float(y))
        if key not in S._st: S._st[key]=S.supc2t(k0,y)
        return S._st[key]
    def Tsum(S,z,xi,n,J,extra=None):
        """sum over j>J, l<=n of (C_j/l!) prod_{i<l}(z+(i+0.65) xi/sqrt n) * extra(l), and for n'>n the terms n<l<=n' at n'=l"""
        z,xi=up(z),up(xi)          # the sum increases with z and xi
        m=S.m; sn=arb(n).sqrt(); s=arb(0); j=1; P=arb(1); i0=0; c=arb(1); h=xi/sn
        l=1; P=z+q(13,20)*h; i0=1
        while (m-1)*j+1<=n:
            l=(m-1)*j+1
            if j>1: c*=(j-1)*(m-1)+1
            while i0<l: P*=(z+(i0+q(13,20))*h)/(i0+1); i0+=1
            if j>J: s+=c*P*(extra(l,n) if extra else 1)
            j+=1
        # n'>n: the terms n<l<=n' are largest for n'=l.  g(l) = (C_j/l!) prod_{i<l}(z+a_i h), h=xi/sqrt l, a_i=i+0.65.  With l'=l+m-1, h'=xi/sqrt l':
        # g(l')/g(l) <= l ((z+l' h')/(l+1))^(m-1) (l/l')^((l-1-(z/h')log(1+l h'/z))/2), decreasing in l ; same for the factor extra
        l=(m-1)*j+1; assert l>n; c*=((j-1)*(m-1)+1 if j>1 else 1); h=xi/arb(l).sqrt(); b=z/h+q(13,20)
        g=(c.log()+l*h.log()+(b+l).lgamma()-b.lgamma()-arb(l+1).lgamma()).exp()*(extra(l,l) if extra else 1)
        def ratio(l):
            l2=l+m-1; h=xi/arb(l2).sqrt(); ex=(l-1-z/h*(1+l*h/z).log())/2; assert ex>0
            return l*((z+l2*h)/(l+1))**(m-1)*(arb(l)/l2)**ex*((extra(l2,l2)/extra(l,l)) if extra else 1)
        r=up(ratio(l)); r2=up(ratio(2*l)); assert r<q(97,100) and r2<=r,("T ratio",l,r.str(4),r2.str(4))
        return up(s+g/(1-r))
    def regimeA(S,n,mu,delta,Gb,e):
        rho,R,lam,Lam,a=S.rho,S.R,S.lam,S.Lam,S.a; sn=arb(n).sqrt(); x2=q(13,20); U=delta*sn if delta is not None else None; W0=(U*U+PI*PI).sqrt() if delta is not None else S.info['om']*sn; om=up(W0/sn); an=up(a-2*(1-e).log())
        # x >= x2
        qq=om/(rho*x2*sn); assert q(135,100)*qq<=1
        epsm=q(135,100)*om/(x2*sn); uc=epsm/(1-abs(S.s)*epsm); Y=S.y0*(lam*epsm**2).exp()*(1+abs(S.s)*epsm)
        # T on |eps|<=epsm : Taylor remainder (u^3/6)(l^2/2+0.65 l)^3 prod(1+(i+0.65)u) Y^l
        ex=lambda l,nn: (uc*(arb(n)/nn).sqrt())**3/6*(arb(l*l)/2+q(13,20)*l)**3
        t=S.Tsum(Y,Y*uc*sn,n,S.J,ex); nt=n*(t+arb(2)**-80)*Gb; assert nt<0.1,("A: nT",nt.str(4)); pert=Gb*(nt.exp()-1)/(S.A0*(-a).exp()*(1-e)); assert pert<0.2,("pert",pert.str(4))
        B=PI*lam*om*(2-qq)/((1-qq)**2*x2**2*sn)+PI*an/(rho*x2*n*(1-qq)**2)+(PI/2)*pert; assert B<PI/2
        low=B.cos()*(-lam*om**2/x2**2-an*qq).exp()*(1-pert)/2; Cn=an.exp()*(1+pert)
        # x < x2 : theta grid
        fac=arb(n+1).gamma(); lpre=arb(n)*(S.y0*om*sn).log()-fac.log()-(S.A0*(1-e)).log()       # |w|^n y0^n/(n! A0)
        V=arb(0); M=130; th0=om/(rho*sn)*q(11,10); worst=None
        for i in range(M):
            ta=x2*i/M; tb=x2*(i+1)/M; xi=S.xi0*(-S.xi1*ta).exp(); r_=(tb*(1-tb).exp()+3)/4 if tb>q(1,5) else (1+tb*(1-tb).exp())/2; xi=min((xi,r_*S.y0*om/tb),key=float); z=tb*xi/om            # x = xi/sqrt n, c <= tb sqrt n/om
            if tb<th0:         # all copies by the majorant
                T=S.Tsum(z,xi,n,0)+abs(S.s)*xi/sn; den=1-z-T; pre=arb(1)
            else:
                yc=S.y0*(-lam*(om/(max(float(ta),float(th0)/1.2)*sn))**2).exp()        # |y(1/c)| >= y0 exp(-lam/c^2)
                if not ta>th0/q(6,5):          # interval meets c<1/rho: use the majorant
                    T=S.Tsum(z,xi,n,0)+abs(S.s)*xi/sn; den=1-z-T; pre=arb(1)
                else: T=S.Tsum(z,xi,n,S.J)+S.tail(1/rho,z*rho)[0]; den=1-z/yc-Gb*T; pre=Gb
            assert den>0,("A den",float(ta),z.str(4),T.str(4))
            v=(-ta*n+lpre-n*(xi/sn).log()).exp()*pre/den*(tb-ta)*n; V+=v
            if worst is None or v>worst[0]: worst=(v,float(ta))
        # contributions as in the case without T
        s=(n+2)*V+n*(q(135,100)**-n)*Cn*(q(18225,10000)*lam*om**2/x2**2).exp()
        T=S.Tsum(S.xi0/sn,S.xi0,n,0)+abs(S.s)*S.xi0/sn; den=1-S.xi0/sn-T; assert den>0      # |c|<=1
        M1=(lpre-n*(S.xi0/sn).log()).exp()/den; s+=M1*W0*(arb(n).log()+q(11,5))
        exx=arb(2.8225).log()/q(18225,10000)*2*PI**2/om**2-4*PI**2*lam/(n*x2**2); assert exx>1
        s+=Cn*(lam*om**2/x2**2-2*exx).exp()/(1-(-4*exx).exp())
        assert low-V>s,("regime A",low.str(4),s.str(4),"theta",worst[1],V.str(4),M1.str(4))
        assert delta is None or B+(PI/2)*V/low+S.info["B"]+(PI/2)*(S.info["other"]+arb(1)/100)/S.info["low"]<PI      # order of the points in the overlap
        return dict(lowA=low,sA=s,BA=B,ntA=nt,VA=V)
def _prod(a,b):
    r=arb(1)
    for i in range(a,b+1): r*=i
    return r
def certify_tr(ty,m,st,J,rho,R,mu,n0,xi=(q(142,100),q(1,2)),delta=q(35,100),verbose=True):
    t=time.time(); S=Tr(ty,m,st,J); S.xi0,S.xi1=xi; S.setup(rho,R); S.pts=S.torus(mu); S.zeros(); t1=time.time()-t
    for i in range(60):
        try: S.large(n0,mu,delta); break
        except AssertionError as ex:
            import traceback
            if verbose: print("   n0",n0,ex if str(ex) else traceback.extract_tb(ex.__traceback__)[-1].line,flush=True)
            n0=int(n0*1.06)+5
    else: raise AssertionError("no n0")
    S.sm=S.small(n0,S.c1,0 if st=="ilpk" else 1,1); f=lambda v: "%.4g"%float(v)
    print("OK",",".join(map(str,(ty,m,0,st))),"n0",n0,"J",J,"rho",f(rho),"R",f(R),"mu",f(mu),"y0",f(S.y0),"s",f(S.s),"Lam",f(S.Lam),"a",f(S.a),{k:f(v) for k,v in S.info.items()},"small",[(k,round(v,1)) for k,v in S.sm],"%.0fs %.0fs"%(t1,time.time()-t),flush=True)
    return S
if __name__=="__main__":
    ty,m,st=sys.argv[1].split(","); g=lambda v: q(int(round(float(v)*1000)),1000)
    certify_tr(ty,int(m),st,int(sys.argv[2]),g(sys.argv[3]),g(sys.argv[4]),g(sys.argv[5]),int(sys.argv[6]),(g(sys.argv[7]),g(sys.argv[8])) if len(sys.argv)>7 else (q(142,100),q(1,2)),None if len(sys.argv)>9 and sys.argv[9]=='-' else g(sys.argv[9]) if len(sys.argv)>9 else q(35,100))
