"""Five-link exchange-only CNOT with first-order differential cancellation.
One time unit is a full SWAP at the maximum available exchange strength.
"""
from hardware import layers
from math import acos, asin, pi, sqrt
from pathlib import Path
import csv
p=acos(-1/sqrt(3))/pi
q=asin(1/3)/pi
powers={'1':1.,'h':.5,'-h':1.5,'p':p,'-p':2-p,'q':q,'1-q':1-q}
def pulse(t,*edges):
    return (t,tuple(int(j in edges) for j in range(5)))

def baseline():
    out=[]
    for layer in layers:
        t=max(powers[w] for j,w in layer)
        out.append((t,tuple(sum(powers[w]/t for k,w in layer if k==j) for j in range(5))))
    return out

def fractional(h,R):
    # Area h*pi mod 2*pi. Integral of exp(i theta) = -R exp(i h*pi).
    if h==.5:
        return [pulse(1,2),pulse(1/pi),pulse(.5,2),pulse(1/pi+R),pulse(1,2)]
    assert h==1.5
    return [pulse(1/pi),pulse(.5,2),pulse(R),pulse(1,2),pulse(1/pi)]

def echo_window(left,h,right):
    L=sum(t for t,_ in left)
    R=sum(t for t,_ in right)
    frac=fractional(h,R)
    U=R+sum(t for t,_ in frac)
    seq=list(left)
    for j in range(1,7):
        seq.append(pulse(1,2))
        if j==3:seq.append(pulse(L+U/2))
        if j==4:seq.append(pulse(U/2))
        seq.extend([pulse(1,1,3),pulse(1,0,4)])
    return [x for x in seq+frac+right if x[0]>0]

def blocks():
    left=[]
    out=[]
    for layer in layers:
        local=[(j,powers[w]) for j,w in layer if j!=2]
        if local:
            t=max(v for j,v in local)
            left.append((t,tuple(sum(v/t for k,v in local if j==k) for j in range(5))))
        for j,w in layer:
            if j==2:
                out.append((left,powers[w]))
                left=[]
    return [echo_window(a,h,left if i==len(out)-1 else []) for i,(a,h) in enumerate(out)]

def verify():
    import numpy as np
    X=np.array([[0,1],[1,0]],complex)
    Y=np.array([[0,-1j],[1j,0]])
    Z=np.diag([1.,-1.])
    I=np.eye(64)
    def op(j,M):return np.kron(np.eye(1<<j),np.kron(M,np.eye(1<<(5-j))))
    D=np.array([sum((1 if j<3 else -1)*op(j,M) for j in range(6))/2 for M in (X,Y,Z)])
    ids=np.arange(64)
    def swap(j):
        k=4-j
        return I[ids^((((ids>>k)^(ids>>(k+1)))&1)*(3<<k))]
    swaps=[swap(j) for j in range(5)]
    def step(t,v):
        U=I
        for j,s in enumerate(v):
            if s:
                z=np.exp(1j*pi*s*t)
                U=((1+z)*U+(1-z)*swaps[j]@U)/2
        return U
    def path(seq):
        U=I
        integral=np.zeros_like(D)
        for t,v in seq:
            # Internal exchange leaves D invariant. Isolated middle pulse
            # integrates D via its zero, +pi and -pi frequencies.
            if v[2]:
                assert sum(v)==1
                F=swaps[2]
                A=(D+F@D@F)/2
                B=D-A
                C=1j*F@B
                x=t*pi*v[2]
                avg=A+B*np.sin(x)/x+C*(1-np.cos(x))/x
            else:avg=D
            integral+=t*(U.conj().T@avg@U)
            U=step(t,v)@U
        return U,integral
    product=I
    for j,seq in enumerate(blocks()):
        U,Dbar=path(seq)
        residue=max(np.linalg.norm(a,ord='fro') for a in Dbar)
        print('window',j+1,'duration',sum(t for t,_ in seq),'max integrated Frobenius norm',residue)
        if residue>1e-10:raise ArithmeticError('moment')
        product=U@product
    base=I
    for t,v in baseline():base=step(t,v)@base
    err=np.linalg.norm(product-base,ord='fro')
    print('six-spin propagator residual',err)
    if err>1e-10:raise ArithmeticError('gate')
    with Path(__file__).with_name('chain_controls.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['design','window','duration','A3A2','A2A1','A1B1','B1B2','B2B3'])
        for name,seqs in [('original',[baseline()]),('echo',blocks())]:
            print(name,'steps',sum(map(len,seqs)),'duration',sum(t for seq in seqs for t,v in seq))
            for j,seq in enumerate(seqs):
                for t,v in seq:
                    assert t>0 and all(0<=a<=1 for a in v)
                    w.writerow([name,j+1,t,*v])
if __name__=='__main__':verify()

