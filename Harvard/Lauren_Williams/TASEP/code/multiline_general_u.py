"""Experiment (not a theorem): a multiline queue formula with both sets of variables.
For every multiline queue Q this program forms C(n,3) factors x_a + u_(n+1-b) by the rule in the last remark of Section 5 and
compares the sum over all Q of type w with the stationary weight psi_w, in exact arithmetic at random integers.
Result: correct for all states w with at most one recoil (letter k with k+1 to its left, w written with 1 first) for n <= 6 ;
for states with two or more recoils the rule is in general wrong.
Sites are 0..n-1 ; bully paths move in the direction +1, words are read in the direction -1. Standard library only.
usage: python3 multiline_general_u.py n [seed]"""
import itertools, random, sys, os
from fractions import Fraction as Fr
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import verify as vf
def transport(lab,targets,n,dirn,largest_first):
    """move every label from its site in direction dirn to the first free target site ; returns labels, first covers, free targets"""
    cur={}; cover={}; used=set()
    for h in sorted(lab,reverse=largest_first):
        c=lab[h]
        while c not in targets or c in used:
            if c not in targets: cover.setdefault(c,h)
            c=(c+dirn)%n
        cur[h]=c; used.add(c)
    return cur,cover,[p for p in targets if p not in used]
def swap(A,B,n):                       # neighbouring rows A above B, |A|<|B| : the unmatched balls of B move up
    free=set(B)
    for a in A:
        c=a
        while c not in free: c=(c+1)%n
        free.discard(c)
    return A|free, B-free
def factors(Q,n):
    sites=set(range(n)); balls={1:next(iter(Q[0]))}; cov={}; rows={1:dict(balls)}
    for r in range(2,n):               # ordinary labels of the balls, and first covers of the vacancies
        balls,cov[r],rest=transport(balls,Q[r-1],n,1,False); balls[r]=rest[0]; rows[r]=dict(balls)
    w0={p:l for l,p in balls.items()}; w0={p:w0.get(p,n) for p in range(n)}
    P=set(); vac={n:next(iter(sites-Q[n-2]))}                     # labels of the vacancies, from the last row upwards
    for r in range(n-1,1,-1):
        for h in vac:
            i=cov[r].get(vac[h])
            if i: P.add((i,r,h))
        vac,_,rest=transport(vac,sites-Q[r-2],n,1,True); vac[r]=rest[0]
    S=list(Q); m=len(S)                                              # reversed queue: rows of size n-1,...,1
    for k in range(m):
        for j in range(m-1-k): S[j],S[j+1]=swap(S[j],S[j+1],n)
    row={len(s):s for s in S}; vac={n:next(iter(sites-row[n-1]))}; cu={}
    for r in range(n-1,1,-1): vac,cu[r],rest=transport(vac,sites-row[r-1],n,-1,True); vac[r]=rest[0]
    R=set(); b={1:next(iter(row[1]))}
    assert w0[b[1]]==1 and all(w0[vac[h]]==h for h in vac)          # the swaps do not change the last word
    for r in range(2,n):                                            # balls of the row of size r-1 , labelled from below
        for i in b:
            h=cu[r].get(b[i])
            if h: R.add((i,r,h))
        b,_,rest=transport(b,row[r],n,-1,False); b[r]=rest[0]
    f=[]
    for i in range(1,n-1):
        for h in range(i+2,n+1):
            p=[r for r in range(i+1,h) if (i,r,h) in P]; q=[r for r in range(i+1,h) if (i,r,h) in R]
            f+=[(p[t] if t<len(p) else i, q[t] if t<len(q) else h) for t in range(h-i-1)]
    return w0,f
if __name__=='__main__':
    n=int(sys.argv[1]); random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 1)
    x={p:Fr(random.randint(1,99)) for p in range(1,n+1)}; u={k:Fr(random.randint(1,99)) for k in range(1,n+1)}; tot={}
    for q in itertools.product(*[itertools.combinations(range(n),r) for r in range(2,n)]):
        w0,f=factors([frozenset({0})]+[frozenset(s) for s in q],n); w=vf.rot(tuple(w0[p] for p in range(n-1,-1,-1))); t=1
        for a,b in f: t*=int(x[a]+u[n+1-b])
        tot[w]=tot.get(w,0)+t
    psi=vf.stationary(n,x,{h:u[n+1-h] for h in range(1,n+1)}); rec=lambda w:sum(w.index(k+1)<w.index(k) for k in range(1,n))
    for name,L in (('at most one recoil',[w for w in psi if rec(w)<=1]),('two or more recoils',[w for w in psi if rec(w)>1])):
        if L: print('n=%d, %s: correct for %d of %d states'%(n,name,sum(tot[w]==psi[w] for w in L),len(L)),flush=True)
