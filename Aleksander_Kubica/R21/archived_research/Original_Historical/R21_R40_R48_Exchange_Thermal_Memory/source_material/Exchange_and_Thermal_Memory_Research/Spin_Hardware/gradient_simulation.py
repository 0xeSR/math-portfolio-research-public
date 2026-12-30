"""Static noise sweep on the same five data links. Six data spins, two ports, one bath spin.
All ports stay attached. No rotating-wave or Markov approximation.
"""
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import expm_multiply
from hardware import layers,both

from readout import chsh, witness
M=witness()
from chain import baseline
from gradients import compiled
def simulate(seed=567123):
    n=9; d=1<<n
    eye=sparse.eye(d,format='csr',dtype=complex)
    ids=np.arange(d)
    def swap(i,j):
        a=1<<(n-i-1); b=1<<(n-j-1)
        old=ids^np.where(((ids&a)!=0)^((ids&b)!=0),a+b,0)
        return eye[old,:]
    def exchange(i,j):return swap(i,j)/2-eye/4
    def pauli(i,k):
        a=1<<(n-i-1)
        z=1-2*((ids&a)>0)
        if k==2:return sparse.diags(z.astype(float),format='csr')
        x=eye[ids^a,:]
        return x if k==0 else 1j*x@sparse.diags(z.astype(float),format='csr')
    p=np.arccos(-1/np.sqrt(3))/np.pi
    q=np.arcsin(1/3)/np.pi
    powers={'1':1,'h':.5,'-h':1.5,'p':p,'-p':2-p,'q':q,'1-q':1-q}
    schedule=[sum(np.pi*powers[b]*exchange(a,a+1) for a,b in layer) for layer in layers]
    # Full port strengths are 0.91 and 1.17, in units of inverse slot duration.
    own=sum((.91 if k<3 else 1.17)*exchange(k,6+(k//3)) for k in range(6))
    cross=sum((1.17 if k<3 else .91)*exchange(k,7-(k//3)) for k in range(6))
    rng=np.random.default_rng(seed)
    def randbath():
        fields=sum(rng.normal()*pauli(i,k) for i in (6,7,8) for k in range(3))
        return fields+sum(rng.normal()*exchange(i,j) for i,j in ((6,7),(7,8),(6,8)))
    noise=randbath()+sum(rng.normal()*.4*pauli(i,k) for i in range(6) for k in range(3))
    enc=np.array([[x[0]+np.sqrt(3)*x[2] for x in both(i,j,g,h)]
                for i in range(2) for j in range(2) for g in range(2) for h in range(2)]).T/6
    T=np.kron(enc,np.eye(8))
    psi=rng.normal(size=32)+1j*rng.normal(size=32)
    psi/=np.linalg.norm(psi)
    V=T@np.kron(np.eye(4),psi[:,None])
    W=T.reshape(d,4,32)[:,[0,1,3,2],:].reshape(d,128)
    rows=[]
    for label,seq in [('original',baseline()),('gradient',compiled())]:
        controls=[(t,sum((s*np.pi*exchange(k,k+1) for k,s in enumerate(v) if s),0*eye)) for t,v in seq]
        for strength in [0.,.00025,.0005,.001,.002,.004,.008,.016]:
            state=V.copy()
            drift=strength*(own+noise)
            for t,H in controls:
                state=expm_multiply(-1j*t*(H+drift),state,traceA=0.)
            reduced=(W.conj().T@state).reshape(4,32,4)
            fe=np.linalg.norm(np.einsum('aba->b',reduced)/4)**2
            leak=1-np.linalg.norm(reduced)**2/4
            score=chsh(M,state)
            if not strength:assert abs(fe-1)<1e-11
            rows.append([seed,label,strength,1-fe,leak,score])
            print(label,strength,1-fe,leak,score,flush=True)
    return rows

if __name__=='__main__':
    from pathlib import Path
    import csv
    rows=simulate()
    with Path(__file__).with_name('gradient_sweep.csv').open('w',newline='') as f:
        out=csv.writer(f)
        out.writerow(['seed','control','drift','1-F_e','leakage','CHSH'])
        out.writerows(rows)

