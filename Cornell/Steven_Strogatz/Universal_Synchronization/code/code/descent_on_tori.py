"""Descent on flat tori.  (a) The 81-node state on T^4 traps power laws d^p, 0<p<=1: after a random push the state returns to it.
(b) On T^3 the distance law built from the gradient fields of Theorem 8 (here: 6 vectors e_i and 12 vectors e_i+-e_j) reaches consensus."""
import numpy as np, itertools
rng=np.random.default_rng(3); wrap=lambda z:z-np.round(z)
E4=np.array([e for e in itertools.product((-1,0,1),repeat=4) if sum(map(abs,e))==2]); I4=np.array(list(itertools.product(range(3),repeat=4)))
idx={tuple(v):i for i,v in enumerate(I4)}; A=[];B=[]
for v in I4:
    for e in E4:
        j=idx[tuple((v+e)%3)]; i=idx[tuple(v)]
        if i<j: A.append(i);B.append(j)
A=np.array(A);B=np.array(B)
def descend(x,A,B,df,T,dt0,N):
    for t in range(T):
        d=wrap(x[B]-x[A]); r=np.linalg.norm(d,axis=1); f=(df(np.maximum(r,1e-9))/np.maximum(r,1e-9))[:,None]*d
        g=np.zeros_like(x); np.add.at(g,A,f); np.add.at(g,B,-f)
        s=np.linalg.norm(g,axis=1).max(); x=x+dt0*(1-t/T)*g/max(s,1)
    return x
for p in (0.1,0.3,0.5,0.9,1.0):
    x=I4/3+rng.normal(size=(81,4))*0.01; x=descend(x,A,B,lambda r:p*r**(p-1),4000,.02,81)
    d=wrap(x[B]-x[A]); err=np.abs(d-wrap((I4[B]-I4[A])/3)).max(); print('T^4, 81 nodes, d^%.1f: after a push the edge vectors return to the pattern up to %.1e'%(p,err))
# (b) law on T^3: phi'(r)=exp(int_r m/s ds), m(r) = envelope of the ratio computed over the cell, plus 0.03
K=[(np.array(k),2.) for k in itertools.product((-1,0,1),repeat=3) if sum(map(abs,k))==1]+[(np.array(k),1.) for k in itertools.product((-1,0,1),repeat=3) if sum(map(abs,k))==2]
R=np.linspace(1e-3,3**.5/2+.02,400); u=rng.normal(size=(6000,3)); u/=np.linalg.norm(u,axis=1)[:,None]; m=[]
for r in R:
    e=r*u; e=e[np.abs(e).max(1)<=.5]; T=P=0
    if len(e)==0: m.append(m[-1]); continue
    w=e/r
    for k,f in K:
        c=f*2*(1-np.cos(2*np.pi*e@k)); T=T+c*(k@k); P=P+c*(w@k)**2
    m.append(((T-P)/P).max())
m=np.array(m)+.03; q=np.concatenate([[0],np.cumsum((m[1:]/R[1:]+m[:-1]/R[:-1])/2*np.diff(R))]); lf=-(q-q[-1])
print('T^3: m(0+)=%.3f, so phi\' ~ r^(-%.3f) is integrable'%(m[0],m[0]))
df=lambda r:np.where(r<R[0],np.exp(lf[0])*(r/R[0])**(-m[0]),np.exp(np.interp(r,R,lf)))
# phi itself (to monitor the energy) and a descent that glues nodes once they meet: because phi'(0+) is infinite, two nodes that
# coincide never separate under descent, so they are treated as one node from then on.
def descend_glue(x,ed,df,T=30000,step=.004,tol=2e-3):
    n=len(x); lab=np.arange(n); x=x.copy()
    for t in range(T):
        A=lab[ed[:,0]];B=lab[ed[:,1]]; keep=A!=B; A=A[keep];B=B[keep]
        if len(A)==0: return 1,t
        d=wrap(x[B]-x[A]); r=np.linalg.norm(d,axis=1); j=r.argmin()
        if r[j]<tol: lab[lab==B[j]]=A[j]; continue
        f=(df(r)/r)[:,None]*d; g=np.zeros_like(x); np.add.at(g,A,f); np.add.at(g,B,-f)
        s=np.linalg.norm(g,axis=1).max()
        g+=rng.normal(size=g.shape)*1e-3*s        # tiny noise to leave saddles
        x+=min(step/s,step)*g if s>0 else 0
        if t%4==0: step=max(step*.9998,1e-4)
    return len(set(lab[ed].ravel())),T
ok=0;runs=0;bad=0
for s in range(24):
    N=[12,27][s%2]
    if N==12: ed=[(i,(i+1)%12) for i in range(12)]; x=np.outer(np.arange(12)/12,[1,s%4>1,s%8>3])+rng.normal(size=(12,3))*.02
    else:
        ed=list({tuple(sorted((i,int(j)))) for i in range(27) for j in rng.choice(27,3) if i!=j}|{(i,i+1) for i in range(26)}); x=rng.uniform(size=(27,3))
    ed=np.array(ed); c,t=descend_glue(x,ed,df); z=descend(x.copy(),ed[:,0],ed[:,1],lambda r:r,4000,.02,N); runs+=1
    ok+=c==1; bad+=np.linalg.norm(wrap(z[ed[:,1]]-z[ed[:,0]]),axis=1).max()<2e-2; print((N,c,t),end=' ')
print('\nT^3: consensus with the universal law %d/%d, with the usual squared distance %d/%d'%(ok,runs,bad,runs))
