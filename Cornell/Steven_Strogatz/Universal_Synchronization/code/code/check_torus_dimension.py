import numpy as np, itertools
from scipy.integrate import quad
# (1) lemma: G(k)=int (1-cos k c)(3-(n+2)c^2)(1-c^2)^((n-3)/2) dc >= 0 and equals (2/k) int_0^1 H(kc)(n-1)c(1-c^2)^((n-3)/2)
H=lambda x:2*x-3*np.sin(x)+x*np.cos(x)
for n in (3,4,5,8):
    m=1e9; err=0
    for k in np.linspace(.2,80,120):
        c=np.cos(np.linspace(0,np.pi,20001)); t=np.linspace(0,np.pi,20001)   # c=cos t, weight sin^(n-2)
        f=(1-np.cos(k*c))*(3-(n+2)*c*c)*np.sin(t)**(n-2); G=np.trapezoid(f,t)
        t2=np.linspace(0,np.pi/2,20001); c2=np.cos(t2); G2=2/k*np.trapezoid(H(k*c2)*(n-1)*c2*np.sin(t2)**(n-2),t2)
        m=min(m,G/min(k**4,1)); err=max(err,abs(G-G2))
    print('n',n,'min G (scaled)',round(m,5),'identity error',err)
# (2) lattice networks: smallest eigenvalue of H(k) over all wave vectors
def shell(name,n):
    if name=='Zall':  # all vectors with entries in {-1,0,1} two nonzero (D_n roots)
        return [v for v in itertools.product((-1,0,1),repeat=n) if sum(map(abs,v))==2]
def mineig(n,N,vecs,ws,q):
    ks=np.array(list(itertools.product(range(N),repeat=n)))[1:]
    M=np.zeros((len(ks),n,n))
    for v,w in zip(vecs,ws):
        v=np.array(v,float); r=np.linalg.norm(v); u=v/r
        M+=((w*r**(-q-1))*(1-np.cos(2*np.pi*ks@v/N)))[:,None,None]*(np.eye(n)-(1+q)*np.outer(u,u))
    return np.linalg.eigvalsh(M)[:,0].min()
for n,N in ((3,6),(3,12),(4,4),(4,6),(4,8),(5,6)):
    v=shell('Zall',n); print('T^%d'%n,'D_%d roots, N=%d'%(n,N),{q:round(mineig(n,N,v,[1]*len(v),q),4) for q in (0.3,.5,.6,.7,.9,.99,1.0)})
# mixed shell for T^3 tuned isotropic: e_i weight 2*, (1,1,0) weight 1 -> effect of different lengths under r^p
# (3) universal coupling on T^2,T^3: ratio rho(e)=D_perp/D_par over the Voronoi cell
for n,f1,f2 in ((2,4,1),(3,2,1)):
    K=[(np.array(k),f1) for k in itertools.product((-1,0,1),repeat=n) if sum(map(abs,k))==1]+[(np.array(k),f2) for k in itertools.product((-1,0,1),repeat=n) if sum(map(abs,k))==2]
    rng=np.random.default_rng(0); E=np.concatenate([rng.uniform(-.5,.5,(400000,n))*s for s in (1,.3,.05,.01)])
    r=np.linalg.norm(E,axis=1); u=E/r[:,None]; T=0;P=0
    for k,f in K:
        w=f*2*(1-np.cos(2*np.pi*E@k)); T=T+w*(k@k); P=P+w*(u@k)**2
    rho=(T-P)/P; b=np.linspace(0,n**.5/2,12); print('n',n,'max rho by |e|:',[(round(b[i+1],2),round(rho[(r>b[i])&(r<=b[i+1])].max(),3)) for i in range(11)],'limit at 0: %.4f'%rho[r<.004].max())
import numpy as np, itertools
def mineig(n,N,q):
    vecs=[v for v in itertools.product((-1,0,1),repeat=n) if sum(map(abs,v))==2]
    ks=np.array(list(itertools.product(range(N),repeat=n)))[1:]; M=np.zeros((len(ks),n,n))
    for v in vecs:
        v=np.array(v,float); r=np.linalg.norm(v)/N; u=v/np.linalg.norm(v)
        M+=(r**(-q-1)*(1-np.cos(2*np.pi*ks@v/N)))[:,None,None]*(np.eye(n)-(1+q)*np.outer(u,u))
    return np.linalg.eigvalsh(M)[:,0].min()
for n,N in ((3,5),(3,9),(4,3),(4,5),(4,7),(5,3),(5,5)): print('T^%d N=%d nodes %d'%(n,N,N**n),{q:round(float(mineig(n,N,q)),3) for q in (0,.5,.6,.66,.7,.9,.99,1.0,1.1,1.34,1.5)})
