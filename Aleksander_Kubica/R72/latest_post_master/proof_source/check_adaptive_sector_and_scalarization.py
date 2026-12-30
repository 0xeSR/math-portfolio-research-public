#!/usr/bin/env python3
"""Independent diagnostics; not proofs. Checks exact adaptive sector invariance and
numerical local-first-twirl deletion with nonunitary Gram modes."""
import itertools, random
from collections import Counter
import numpy as np

rng = random.Random(314159)

def interval_gap(a,b,s,period=None):
    # Inclusive integer cells length s; minimum site distance.
    if period is None:
        return max(0, abs(a-b)*s-(s-1))
    m=period//s
    d=min((a-b)%m,(b-a)%m)
    return max(0,d*s-(s-1))

def adaptive(faults,n,t,top,terminal,guard):
    frozen=[]
    active=set(faults)
    s=top
    while True:
        all_counts=Counter((x//s,y//s) for x,y in faults)
        active_counts=Counter((x//s,y//s) for x,y in active)
        accept=[]
        for c,k in active_counts.items():
            if k==1 and all(c==e or interval_gap(c[0],e[0],s,n)>guard*s or
                             interval_gap(c[1],e[1],s)>guard*s for e in all_counts):
                accept.append(c)
        for c in accept:
            points={v for v in active if (v[0]//s,v[1]//s)==c}
            assert len(points)==1 and all_counts[c]==1
            active-=points
            frozen.append((s,*c,1,"good"))
        if s==terminal:
            frozen.extend((s,*c,k,"bad") for c,k in Counter((x//s,y//s) for x,y in active).items())
            break
        s//=2
    return tuple(sorted(frozen))

def relocate(faults,sig):
    out=set(faults)
    for s,x,y,k,typ in sig:
        if typ!="good": continue
        owned={v for v in out if x*s<=v[0]<(x+1)*s and y*s<=v[1]<(y+1)*s}
        assert len(owned)==1
        out-=owned
        out.add((x*s+rng.randrange(s),y*s+rng.randrange(s)))
    return out

checks=0; multilevel=0; patterns=0
for n,t,top,terminal,guard in [(32,32,8,2,1),(128,128,32,2,2),(512,256,32,2,4),
                                (65536,65536,256,4,100)]:
    for _ in range(250):
        k=rng.randrange(1,60)
        faults=set((rng.randrange(n),rng.randrange(t)) for i in range(k))
        # Add small clusters to force adaptation.
        if rng.random()<.7 and faults:
            x,y=rng.choice(tuple(faults))
            for _ in range(rng.randrange(1,4)):
                faults.add(((x+rng.randrange(3))%n,min(t-1,y+rng.randrange(3))))
        sig=adaptive(faults,n,t,top,terminal,guard)
        patterns+=1
        if len({z[0] for z in sig if z[-1]=='good'})>1: multilevel+=1
        for _ in range(12):
            f2=relocate(faults,sig)
            assert len(f2)==len(faults)
            assert adaptive(f2,n,t,top,terminal,guard)==sig
            checks+=1
print(f"Sector relocation random diagnostics: {patterns} patterns, {checks} relocations, {multilevel} multilevel good patterns; PASS")
# Exhaustively enumerate all good-leaf relocations for small sparse patterns.
exhaustive=0
for faults in [{(1,1),(7,7)}, {(0,1),(2,2),(7,7)}, {(0,0),(15,15),(4,4)}]:
    n=t=16; top=4; terminal=1; guard=1
    sig=adaptive(faults,n,t,top,terminal,guard)
    good=[z for z in sig if z[-1]=='good']
    bad=set(faults)
    regions=[]
    for s,x,y,k,typ in good:
        reg=set(itertools.product(range(x*s,(x+1)*s),range(y*s,(y+1)*s)))
        bad-=reg; regions.append(sorted(reg))
    for positions in itertools.product(*regions):
        f2=bad|set(positions)
        assert adaptive(f2,n,t,top,terminal,guard)==sig
        exhaustive+=1
print(f"Sector exhaustive small relocation diagnostics: {exhaustive}; PASS")

# Local scalarization numerical diagnostic on eight qubits. The large theoretical
# guard is replaced here by checking actual disjoint padded supports/gate sets:
# E1 [0,1], mode uses row1 pair (7,0); E2 [1,2], mode uses row2 pair (2,3).
# E2 start twirl pairs (1,2),(3,4) disjoint from E1 effect/data at row1.
# E1 start twirl pairs (6,7),(0,1); E2 deleted first.
nr=np.random.default_rng(161803)
n=8; D=2**n
I2=np.eye(2,dtype=complex); pauli=[I2,np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]],complex),np.diag([1,-1]).astype(complex)]
B=np.sqrt(2)*np.array([[0,1],[0,0]],complex) # normalized HS1, traceless nonunitary
pairs=[[(0,1),(2,3),(4,5),(6,7)],[(1,2),(3,4),(5,6),(7,0)]]
def haar4():
    a=nr.normal(size=(4,4))+1j*nr.normal(size=(4,4))
    q,r=np.linalg.qr(a); z=np.diag(r); return q*(z/np.abs(z)).conj()
def axis_apply(t,A,sites):
    axes=list(sites)
    other=[i for i in range(t.ndim) if i not in axes]
    perm=axes+other
    tt=t.transpose(perm)
    out=(A@tt.reshape(2**len(axes),-1)).reshape(tt.shape)
    return out.transpose(np.argsort(perm))
def conj(rho,A,sites):
    return axis_apply(axis_apply(rho,A,sites),A.conj(),[i+n for i in sites])
def depol(rho,sites):
    # Exact local first-design average, using independent single-qubit Pauli
    # twirls (their tensor product is a pair 1-design).
    for x in sites:
        rho=sum(conj(rho,P,[x]) for P in pauli)/4
    return rho
def mk_mode(U,localB,which):
    A=U@localB@U.conj().T
    vec=[A,localB]
    gram=np.array([[np.trace(x.conj().T@y)/4 for y in vec] for x in vec])
    vals, V=np.linalg.eigh(gram)
    idx=which
    assert vals[idx] > 1e-12
    mode=sum(V[j,idx]*vec[j] for j in range(2))/np.sqrt(vals[idx])
    assert abs(np.trace(mode.conj().T@mode)/4-1)<1e-10
    return mode

def evaluate(gates,events,twirls):
    rho=(np.eye(D,dtype=complex)/D).reshape((2,)*(2*n))
    for row in range(4):
        for pair in pairs[row%2]:
            if (row,pair) in twirls:
                rho=depol(rho,pair)
            else: rho=conj(rho,gates[row,pair],pair)
        for sites,A in events.get(row,[]):
            rho=conj(rho,A,sites)
    result=np.trace(rho.reshape(D,D))
    assert abs(result.imag)<1e-10
    return result.real

maxerr=0.0
for trial in range(8):
    gates={(r,p):haar4() for r in range(4) for p in pairs[r%2]}
    A1=mk_mode(gates[1,(7,0)],np.kron(I2,B),trial%2)
    A2=mk_mode(gates[2,(2,3)],np.kron(I2,B),(trial//2)%2)
    E1={1:[((7,0),A1)]}
    E12={1:[((7,0),A1)],2:[((2,3),A2)]}
    E123={**E12,3:[((4,),B)]}
    T2={(1,(1,2)),(1,(3,4))}
    T1={(0,(6,7)),(0,(0,1))}
    T3={(3,(3,4))}
    # Check removal of latest raw, then latest good, then first good. At all
    # other rows/gates hold arbitrary nontrivial unitaries fixed.
    values=[(evaluate(gates,E123,T3),evaluate(gates,E12,set())),
            (evaluate(gates,E12,T2),evaluate(gates,E1,set())),
            (evaluate(gates,E1,T1),1.0),
            (evaluate(gates,E123,T1|T2|T3),1.0)]
    for x,y in values: maxerr=max(maxerr,abs(x-y)); assert abs(x-y)<2e-10,(trial,x,y)
print(f"Nonunitary Gram-mode causal deletion diagnostics: {8*4} exact-twirl numerical identities, max abs residual {maxerr:.3e}; PASS")
