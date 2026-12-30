"""Nine-spin closed-system test. Six data spins, two ports, one bath spin.
All ports stay attached. No rotating-wave or Markov approximation.
"""
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import expm_multiply
from hardware import layers,both

from readout import chsh, witness
M=witness()
def simulate(seed=567123,verbose=True):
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
    noise=[randbath() for _ in schedule]
    enc=np.array([[x[0]+np.sqrt(3)*x[2] for x in both(i,j,g,h)]
                for i in range(2) for j in range(2) for g in range(2) for h in range(2)]).T/6
    T=np.kron(enc,np.eye(8))
    psi=rng.normal(size=32)+1j*rng.normal(size=32)
    psi/=np.linalg.norm(psi)
    V=T@np.kron(np.eye(4),psi[:,None])
    W=T.reshape(d,4,32)[:,[0,1,3,2],:].reshape(d,128)
    diff=exchange(2,6)
    results=[]
    for label,match,off,bath in [('matched',1,0,1),('matched_stronger',1,0,3),
                                   ('small_mismatch',1,.002,1),('large_mismatch',1,.08,1),
                                   ('unmatched',0,0,1)]:
        state=V.copy()
        for op,fluc in zip(schedule,noise):
            H=op+own+match*cross+bath*fluc+off*diff
            state=expm_multiply(-1j*H,state,traceA=0.)
        reduced=(W.conj().T@state).reshape(4,32,4)
        fe=np.linalg.norm(np.einsum('aba->b',reduced)/4)**2
        leak=1-np.linalg.norm(reduced)**2/4
        if label.startswith('matched'):assert abs(fe-1)<1e-11
        if off:assert 1-fe<=np.sin(13*.5*off)**2+1e-11
        if not match:assert fe<.95
        score=chsh(M,state)
        if label.startswith("matched"): assert abs(score-np.sqrt(8))<1e-11
        results.append((seed,label,fe,max(leak,0),score))
        if verbose:print('%-20s F_e %.12f, leakage %.12f, S %.10f'%(label,fe,max(leak,0),score))
    return results
if __name__=='__main__':
    import sys,csv
    from pathlib import Path
    simulate()
    if '--sweep' in sys.argv:
        data=[r for i in range(32) for r in simulate(567123+i,False)]
        with Path(__file__).with_name('sweep.csv').open('w',newline='') as f:
            writer=csv.writer(f)
            writer.writerow(['seed','condition','entanglement_fidelity','leakage','CHSH'])
            writer.writerows(data)
        for tag in dict.fromkeys(r[1] for r in data):
            rows=[r for r in data if r[1]==tag]
            errs=[1-r[2] for r in rows]
            print('%-20s min/median/max 1-F_e %.9g %.9g %.9g, median leakage %.9g, S range [%.9g, %.9g]'%(
                tag,min(errs),np.median(errs),max(errs),np.median([r[3] for r in rows]),min(r[4] for r in rows),max(r[4] for r in rows)))
