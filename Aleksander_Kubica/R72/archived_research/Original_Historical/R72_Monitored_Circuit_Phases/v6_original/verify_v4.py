
from fractions import Fraction as F
from itertools import product
from math import sqrt
import numpy as np

# The actual parity polynomial, independent of norm estimates.
for n in range(9):
    for bits in product((0,1), repeat=n):
        p=1
        for bit in bits: p*=1-2*bit
        assert (1-p)//2==sum(bits)%2
print("Parity polynomial: exhaustive for 0..8 exact-component indicators")

# Exact systematic projection rounding. Rational eigenvalues e_i, sum k.
cases=[([F(1,3),F(2,3)],1),([F(2,3),F(2,3),F(2,3)],2),
       ([F(1,7),F(3,7),F(4,7),F(6,7)],2),([F(0),F(1),F(1,2),F(1,2)],2)]
for e,k in cases:
    bounds=[F(0)]
    for a in e: bounds.append(bounds[-1]+a)
    assert bounds[-1]==k
    breaks=sorted(set([F(0),F(1)]+[a%1 for a in bounds]))
    probs=[F(0)]*len(e)
    for lo,hi in zip(breaks,breaks[1:]):
        u=(lo+hi)/2
        selected=[j for j in range(len(e)) if any(bounds[j]<=u+l<bounds[j+1] for l in range(k))]
        assert len(selected)==k
        for j in selected:probs[j]+=hi-lo
    assert probs==e
print("Systematic projection rounding: exact rational rank/inclusion checks")

# Direct numerical sanity checks for pure-state negativity block and branch trace norm.
rng=np.random.default_rng(20261224)
for d in (2,3,4):
    for _ in range(40):
        lam=rng.dirichlet(np.ones(d)); lam.sort();lam=lam[::-1]
        nu=np.sqrt(lam).sum()**2-1
        # Matricize the minus vector across complete copies.
        mat=np.zeros((d*d,d*d))
        for i in range(d):
            for j in range(i+1,d):
                q=sqrt(lam[i]*lam[j])/2
                mat[i*d+i,j*d+j]+=q;mat[j*d+j,i*d+i]+=q
                mat[i*d+j,j*d+i]-=q;mat[j*d+i,i*d+j]-=q
        assert np.linalg.svd(mat,compute_uv=False).sum()+1e-12>=nu/2
        v=np.zeros(d*d)
        v[::d+1]=np.sqrt(lam)
        sigma=np.diag([1]+[0]*(d-1))
        diff=np.outer(v,v)-np.kron(np.diag(lam),sigma)
        delta=1-lam[0];g=delta+sqrt(4*delta-3*delta*delta)
        assert abs(np.abs(np.linalg.eigvalsh(diff)).sum()-g)<1e-10
        assert g<=3*nu+1e-12
print("Negativity block and explicit pure-state branch risk: 120 deterministic numeric samples (sanity checks, not formal proof)")

