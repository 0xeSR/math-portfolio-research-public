"""Positive exchange schedule for arbitrary static, site-dependent vector fields.
Integrals are tested on actual physical control matrices in a single-excitation
sector, where every number-projection matrix element is accessible.
"""
from math import pi, sin, tan
import numpy as np
from hardware import layers
from chain import powers, baseline
import csv
from pathlib import Path

def shape(w):
    # Dimensionless angle in units of pi. Normalized exchange rate one.
    b=(w-1.5)%2+1.5
    if b>=2:
        return [(b/2,1),(-2*sin(pi*b/2)/pi,0),(b/2,1)]
    d=-tan(pi*b/2)/pi
    return [(d,0),(b,1),(d,0)]

def merge(pulses,n,T):
    times={0.,1.}
    paths={}

    for k,s in pulses.items():
        length=sum(t for t,_ in s)
        intervals=[]
        start=0.
        for dt,rate in s:
            end=min(1.,start+dt/length)
            times.add(end)
            intervals.append((start,end,rate*length/T))
            start=end
        paths[k]=intervals
    grid=sorted(times)
    for a,b in zip(grid,grid[1:]):
        if b-a<1e-14:continue
        rates=[0.]*(n-1)
        for k,s in paths.items():
            rates[k]=next(r for lo,hi,r in s if lo<=(a+b)/2<hi)
        yield (T*(b-a),tuple(rates))

def compile_layer(n,target):
    assert n>=3 and target and len({k%2 for k in target})==1
    assert all(0<=k<n-1 for k in target)
    parity=next(iter(target))%2
    T=max(sum(t for t,_ in shape(1+w)) for w in [0.,*target.values()])
    for j in range(2*n):
        edges=range((parity+1+j)%2,n-1,2)
        yield list(merge({k:shape(1+(target.get(k,0) if j==2*n-1 else 0)) for k in edges},n,T))

def schedules():
    return [list(compile_layer(6,{k:powers[w] for k,w in layer})) for layer in layers]

def compiled():
    return [s for layer in schedules() for step in layer for s in step]

def check(n,path,goal):
    # One-excitation sector, triplet phase removed.
    I=np.eye(n,dtype=complex)
    U=I.copy()
    val=np.zeros((n,n,n),complex)
    t=0.
    def create(rates,dt):
        W=I.copy()
        for j,r in enumerate(rates):
            if r:
                u=I[j]-I[j+1]
                W+=.5*np.expm1(1j*pi*r*dt)*np.outer(u,u)
        return W
    nodes,weights=np.polynomial.legendre.leggauss(18)
    for step in path:
        for dt,rates in step:
            assert all(0<=r<=1 for r in rates)
            assert not any(a*b for a,b in zip(rates,rates[1:]))
            for x,w in zip(nodes,weights):
                V=create(rates,.5*dt*(x+1))@U
                val+=.5*dt*w*(V.conj()[:,:,None]*V[:,None,:])
            t+=dt
            U=create(rates,dt)@U
    err=np.max(np.abs(U-create(goal,1)))
    residual=np.max(np.abs(val-t*I/n))
    if max(err,residual)>1e-10:raise ArithmeticError((n,err,residual))
    return (t,err,residual)
if __name__=='__main__':
    checks=[]
    with Path(__file__).with_name('gradient_controls.csv').open('w',newline='') as f:
        out=csv.writer(f)
        out.writerow(['FW_slot','matching','duration','A3A2','A2A1','A1B1','B1B2','B2B3'])
        for idx,(path,(t,v)) in enumerate(zip(schedules(),baseline())):
            checks.append(check(6,path,[a*t for a in v]))
            for j,step in enumerate(path):
                for dt,rates in step:out.writerow([idx+1,j+1,dt,*rates])
    print('CNOT',len(compiled()),'intervals, time',sum(r[0] for r in checks))
    rng=np.random.default_rng(723)
    for n in range(3,13):
        for parity in (0,1):
            goal={j:rng.uniform(0,2) for j in range(parity,n-1,2)}
            checks.append(check(n,list(compile_layer(n,goal)),[goal.get(k,0) for k in range(n-1)]))
    print('checks',len(checks),'max amplitude residual',max(r[1] for r in checks),
          'max moment residual',max(r[2] for r in checks))

