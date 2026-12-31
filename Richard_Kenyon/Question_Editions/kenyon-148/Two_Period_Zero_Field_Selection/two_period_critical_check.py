import numpy as np, scipy.optimize as so, math,random
rng=np.random.default_rng(20261231)
random.seed(20261231)
def calc(C,a,h,theta,eps):
    C=np.array(C);a=np.array(a)
    S=lambda u: np.mean(C*u/(1+C*u))
    u0=so.brentq(lambda u:S(u)-h,1e-15,1e6)
    # phase zero
    r=so.brentq(lambda r:np.mean(np.angle(1+C*r*np.exp(1j*theta)))/theta-h,1e-15,1e6,xtol=1e-15)
    ub=r*np.exp(1j*theta)
    L=lambda u:h*np.log(u)-np.mean(np.log(1+C*u))
    b=L(ub).real-L(u0)
    l0=np.mean(u0/(a+u0))
    lb=np.mean(np.angle(1+ub/a))/theta
    delta=eps*(lb-l0)
    U0=np.mean(C/(1+C*u0)**2);V0=np.mean(a/(a+u0)**2)
    U=lambda u:np.mean(C/((1+C*u)*(1+C*u0)))
    V=lambda u:np.mean(a/((a+u)*(a+u0)))
    P0=eps*V0/U0*(np.mean(a/(a+u0)**3)/V0-np.mean(C**2/(1+C*u0)**3)/U0)
    J=lambda u:np.mean(np.log(1+u/a))-lb*np.log(u)
    def K(u):return -V(u)/U(u)+eps*delta/((u-u0)*U(u))
    ratios=[];signs=[];loss=[]
    for R in np.exp(np.linspace(np.log(r*.7),np.log(r*1.3),15)):
      target=L(u0)+b
      ell=lambda t:L(R*np.exp(1j*t)).real-target
      if ell(0)>0 or ell(np.pi)<0:continue
      th=so.brentq(ell,0,np.pi,xtol=1e-14)
      u=R*np.exp(1j*th)
      xi=L(u).imag
      if abs(u-u0)<.05:
        ratios.append(delta/(U0*abs(u-u0)**2)/P0)
        signs.append(eps*K(u).imag/(u.imag*P0))
      D=eps*(J(u).real-J(ub).real)*np.sign(R-r)
      loss.append(D)
    assert delta>=-1e-11 and b>=-1e-12
    assert min(loss)>-1e-8, (C,a,h,theta,eps,min(loss))
    return b,ratios,signs
checks=0;mx=0;mn=100
for _ in range(100):
 C=rng.uniform(.4,1.5,size=3)
 eps=random.choice([1,-1]);a=rng.uniform(.1,.5,size=2)/max(C) if eps==1 else rng.uniform(1.5,2.5,size=2)/min(C)
 h=10**rng.uniform(-5,-.4);theta=rng.uniform(.005,2.9)
 b,rr,ss=calc(C,a,h,theta,eps)
 if b<.001 and rr:
  mx=max(mx,max(rr));mn=min(mn,min(ss));checks+=len(rr)
print('near-critical sampled ratios',checks,'max pole correction / P0',mx,'min derivative/P0',mn)
