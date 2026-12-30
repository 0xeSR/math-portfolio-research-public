"""Six-spin test of slow independent gradients plus static exchange calibration errors.
All 16 logical/gauge columns, exact piecewise-constant evolution up to rounding.
"""
import numpy as np
from pathlib import Path
import csv
from chain import baseline
from gradients import compiled
from hardware import both
I=np.eye(64)
ids=np.arange(64)
def exchange(j):
    k=4-j
    return I[ids^((((ids>>k)^(ids>>(k+1)))&1)*(3<<k))]/2-I/4
E=[exchange(j) for j in range(5)]
spin=[np.kron(np.eye(1<<j),np.kron(P/2,np.eye(1<<(5-j)))) for j in range(6) for P in
      (np.array([[0,1],[1,0]]), np.array([[0,-1j],[1j,0]]),np.diag([1.,-1.]))]
def code(a,b,g,h):
    return np.array([x[0]+np.sqrt(3)*x[2] for x in both(a,b,g,h)])/6
enc=np.stack([code(a,b,g,h) for a in range(2) for b in range(2)
              for g in range(2) for h in range(2)],axis=1)
target=enc.reshape(64,4,4)[:,[0,1,3,2],:].reshape(64,16)
def run(path,field,eps):
    cache={}
    state=enc.copy()
    for t,v in path:
        key=(t,v)
        if key not in cache:
            H=field+sum(np.pi*c*(1+e)*A for c,e,A in zip(v,eps,E))
            w,U=np.linalg.eigh(H)
            cache[key]=(U*np.exp(-1j*t*w))@U.conj().T
        state=cache[key]@state
    M=(target.T@state).reshape(4,4,4,4)
    f=np.linalg.norm(np.einsum("abad->bd",M)/4)**2/4
    l=1-np.linalg.norm(M)**2/16
    return 1-f,l
if __name__=='__main__':
    C=compiled()
    B=baseline()
    paths=[B,C]
    for path in paths:
        assert abs(run(path,0.,[0.]*5)[0])<1e-10
    with Path(__file__).with_name('stress.csv').open('w',newline='') as out:
        writer=csv.writer(out)
        writer.writerow(['seed','field_sd','exchange_sd','base_error','base_leak','compiled_error','compiled_leak'])
        for field_sd,exchange_sd in [(0.00025,0.),(.001,0.),(.004,0.),(.001,1e-5),(.001,1e-4),(.001,1e-3),(.001,.01)]:
            errors=[]
            for seed in range(5500,5532):
                rng=np.random.default_rng(seed)
                drift=sum(u*field_sd*A for u,A in zip(rng.normal(size=18),spin))
                precision=exchange_sd*rng.normal(size=5)
                a,b=run(B,drift,precision)
                c,d=run(C,drift,precision)
                writer.writerow([seed,field_sd,exchange_sd,a,b,c,d])
                errors.append((a,c))
            a,c=np.array(errors).T
            print('field %.4g calibration %.4g median errors %.8g %.8g median ratio %.8g wins %d/32'%(
                field_sd,exchange_sd,np.median(a),np.median(c),np.median(a/c),sum(a>c)),flush=True)

