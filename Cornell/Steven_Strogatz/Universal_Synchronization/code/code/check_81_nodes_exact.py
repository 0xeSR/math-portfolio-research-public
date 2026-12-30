"""Exact (integer) check of the 81-node network on the flat 4-torus.
Nodes: (Z/3)^4 placed at i/3.  Edges: i ~ i+e for the 24 vectors e with two entries +-1 and two entries 0.
Claim: for every wave vector k != 0, with S_k = {e : k.e != 0 mod 3}, the integer matrix
      |S_k| I - sum_{e in S_k} e e^T   is positive semidefinite and S_k is nonempty.
Consequence: for any distance coupling phi with phi'(r) > 0 and r phi''(r) > -phi'(r) at r = sqrt(2)/3
(for instance phi = distance^p, every p > 0) the Hessian is positive definite up to translations,
so this spread-out state is a stable non-consensus state."""
import itertools, sympy as sp
E=[e for e in itertools.product((-1,0,1),repeat=4) if sum(map(abs,e))==2]; assert len(E)==24
worst=None; seen={}
for k in itertools.product(range(3),repeat=4):
    if not any(k): continue
    S=[e for e in E if sum(a*b for a,b in zip(k,e))%3]; assert S
    M=sp.eye(4)*len(S)-sum((sp.Matrix(e)*sp.Matrix(e).T for e in S),sp.zeros(4)); key=tuple(M)
    if key not in seen:
        # PSD test for a symmetric integer matrix: all principal minors >= 0
        seen[key]=all(M.extract(list(I),list(I)).det()>=0 for m in range(1,5) for I in itertools.combinations(range(4),m))
        ev=min(sp.re(x.evalf()) for x in M.eigenvals()); worst=ev if worst is None else min(worst,ev)
    assert seen[key],k
print('all 80 wave vectors pass;',len(seen),'different matrices; smallest eigenvalue about',worst)
