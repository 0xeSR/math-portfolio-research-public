# gradient descent of E = sum_{edges} sum_j phi(eigenangle_j(x_a^* x_b)) on SO(3) / U(2) / U(3): smooth coupling 1-cos versus concave coupling
import numpy as np, sys
from multiprocessing import Pool
def exp_sk(X):   # X: (...,n,n) skew-Hermitian
    w,V=np.linalg.eigh(-1j*X); return (V*np.exp(1j*w)[...,None,:])@V.conj().swapaxes(-1,-2)
def force(g,kind):        # returns Hermitian matrix V diag(phi'(theta)) V^*, theta in (-pi,pi], phi even
    n=g.shape[-1]; H=(g-g.conj().swapaxes(-1,-2))/2j   # = sin(theta)
    if kind=='smooth': return H
    # g normal: diagonalise a generic Hermitian combination
    C=(g+g.conj().swapaxes(-1,-2))/2; w,V=np.linalg.eigh(C*0.61803+H*1.3247)
    lam=np.einsum('...ij,...ik,...kj->...j',V.conj(),g,V); th=np.angle(lam)
    fp=np.sign(th)*(1-np.abs(th)/np.pi)*(np.abs(th)>1e-12)   # phi = |t|(2 pi-|t|)/(2 pi): strictly concave on (0,2 pi)
    return (V*fp[...,None,:])@V.conj().swapaxes(-1,-2)
def energy(g):
    return np.abs(np.angle(np.linalg.eigvals(g))).sum()
def run(args):
    seed,group,n,graph,N,kind,start=args; rng=np.random.default_rng(seed)
    if graph=='ring': E=[(i,(i+1)%N) for i in range(N)]
    else:
        E=[(i,(i+1)%N) for i in range(N)]+[tuple(rng.choice(N,2,replace=False)) for _ in range(N//4)]
    E=np.array(E); I=np.eye(n)
    def rs(s):
        z=rng.normal(size=(N,n,n))+(1j*rng.normal(size=(N,n,n)) if group=='U' else 0); return s*(z-z.conj().swapaxes(-1,-2))/2
    if start=='twist':
        x=np.tile(I.astype(complex),(N,1,1)); a=2*np.pi*np.arange(N)/N
        if group=='O': x[:,0,0]=np.cos(a);x[:,1,1]=np.cos(a);x[:,0,1]=-np.sin(a);x[:,1,0]=np.sin(a)
        else: x[:,0,0]=np.exp(1j*a)
        x=x@exp_sk(rs(.1))
    else: x=exp_sk(rs(6.))
    if group=='O': x=x.real
    deg=np.bincount(E.ravel(),minlength=N).max(); T=6000
    for t in range(T):
        g=x[E[:,0]].conj().swapaxes(-1,-2)@x[E[:,1]]
        F=force(g,kind); G=np.zeros((N,n,n),complex)
        np.add.at(G,E[:,0],1j*F); np.add.at(G,E[:,1],-1j*F)    # move x_a towards x_b
        dt=(.25 if kind=='smooth' else .25*(1-t/T)**1.5+1e-5)/deg*2
        x=x@exp_sk(dt*G)
        if group=='O': x=x.real
        if t%50==0:
            u,_,v=np.linalg.svd(x); x=u@v
    g=x[E[:,0]].conj().swapaxes(-1,-2)@x[E[:,1]]
    return args[1:],energy(g)/len(E)
if __name__=='__main__':
    jobs=[(s,gp,n,gr,N,k,st) for gp,n in (('O',3),('U',2),('U',3)) for gr,N in (('ring',12),('rand',20)) for st in ('twist','random') for k in ('smooth','concave') for s in range(12)]
    from collections import defaultdict; R=defaultdict(list)
    with Pool(9) as p:
        for a,e in p.imap_unordered(run,jobs): R[a].append(e)
    for a in sorted(R): print(a,'reached consensus %d/%d'%(sum(e<2e-2 for e in R[a]),len(R[a])),'worst mean angle %.4f'%max(R[a]))
