# exact average (over an orthonormal basis of noise directions A) of d^2/dt^2 of sum phi(eigenangles of x^* y)
# along the Moebius flow x' = (A - x A^* x)/2, versus the closed formula
import numpy as np, scipy.linalg as sl, itertools
rng=np.random.default_rng(1)
def flow(x,A,t):
    n=len(x); Z=np.zeros((n,n)); X=np.block([[Z,A/2],[A.conj().T/2,Z]])   # acts on (x;1)
    M=sl.expm(t*X); a,b,c,d=M[:n,:n],M[:n,n:],M[n:,:n],M[n:,n:]
    return (a@x+b)@np.linalg.inv(c@x+d)
def ang(x,y): return np.sort(np.angle(np.linalg.eigvals(x.conj().T@y))%(2*np.pi))
phi=lambda t:t*(2*np.pi-t)/10+np.sqrt(np.abs(np.sin(t/2)))
def d(f,t,h=1e-5): return (f(t+h)-f(t-h))/(2*h)
def dd(f,t,h=1e-4): return (f(t+h)-2*f(t)+f(t-h))/h/h
def basis(kind,n):
    B=[]
    E=lambda i,j:np.eye(n)[:,[i]]@np.eye(n)[[j],:]
    if kind=='U': 
        for i in range(n):
            for j in range(n): B+=[E(i,j)/2**.5,1j*E(i,j)/2**.5]   # E|a|^2=1
    if kind=='O': B=[E(i,j) for i in range(n) for j in range(n)]
    if kind=='GrC':
        for i in range(n):
            B.append(E(i,i))
            for j in range(i): B+=[(E(i,j)+E(j,i))/2**.5,1j*(E(i,j)-E(j,i))/2**.5]
    if kind=='GrR':
        for i in range(n):
            B.append(E(i,i)*1.0)
            for j in range(i): B.append((E(i,j)+E(j,i))/2**.5)
    return B
def rnd(kind,n,k=1):
    if kind=='U': return sl.expm(1j*(lambda h:h+h.conj().T)(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))))
    if kind=='O': return sl.expm((lambda h:h-h.T)(rng.normal(size=(n,n))))
    q=np.linalg.qr(rng.normal(size=(n,n))+(1j*rng.normal(size=(n,n)) if kind=='GrC' else 0))[0][:,:k]
    return 2*q@q.conj().T-np.eye(n)
def total(x,y):
    t=ang(x,y); t=t[np.minimum(t,2*np.pi-t)>1e-6]; return np.sum(phi(t))   # eigenvalue 1 contributes exactly 0
def second(kind,x,y):
    h=2e-3; F=lambda t:lambda A:total(flow(x,A,t),flow(y,A,t))
    f0=total(x,y); return sum(F(h)(A)+F(-h)(A)-2*f0 for A in basis(kind,len(x)))/h/h
def formula(kind,x,y):
    th=ang(x,y); n=len(th); tot=0
    for j in range(n):
        if min(th[j],2*np.pi-th[j])<1e-7: continue
        tot+=dd(phi,th[j])*(1-np.cos(th[j]))
    pair=0
    for j in range(n):
        for k in range(j):
            a,b=th[j],th[k]
            if min(a,2*np.pi-a)<1e-7 or min(b,2*np.pi-b)<1e-7 or abs(a-b)<1e-9: continue
            v=(d(phi,a)-d(phi,b))*2*np.sin(a/2)*np.sin(b/2)/np.sin((a-b)/2)
            if kind in('O','GrR') and abs(a+b-2*np.pi)<1e-7: v=0
            if kind=='GrR': v/=2
            pair+=v
    return tot,pair
for kind,n,k in [('U',1,0),('U',2,0),('U',3,0),('U',4,0),('O',3,0),('O',4,0),('O',5,0),('O',6,0)]:
    x,y=rnd(kind,n),rnd(kind,n); a,b=formula(kind,x,y); print(kind,n,'numeric %.5f'%second(kind,x,y),'formula %.5f'%(a+b),'(diag %.4f, pairs %.4f)'%(a,b))
for kind,n,k in [('GrR',3,1),('GrR',5,1),('GrC',3,1),('GrC',4,1),('GrR',4,2),('GrR',5,2),('GrR',6,3),('GrC',4,2),('GrC',5,2)]:
    x,y=rnd(kind,n,k),rnd(kind,n,k); a,b=formula(kind,x,y); th=ang(x,y); print(kind,n,k,'numeric %.5f'%second(kind,x,y),'formula %.5f'%(a+b))
