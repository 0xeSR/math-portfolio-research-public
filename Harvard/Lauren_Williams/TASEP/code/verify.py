"""Checks the expansions in expansions.json against the TASEP itself (exact arithmetic, only the Python standard library).
For every state w of the ring with n = 4, 5 and for the 53 listed states with n = 6 it (1) solves the stationary equations of the Markov chain at random integer
parameters, normalised by psi_id = prod (x_p+v_h)^(h-p-1), (2) divides by the jump-rate product eta_w, and (3) compares with
sum c * prod(x_p+u_k) * S_tau(x;-u), where the double Schubert polynomials are computed from pipe dreams."""
import json, random, itertools, sys, os
from fractions import Fraction as Q
from functools import lru_cache
def states(n): return [(1,)+p for p in itertools.permutations(range(2,n+1))]
rot=lambda w:w[w.index(1):]+w[:w.index(1)]
def stationary(n,x,v):
    st=states(n); ix={w:i for i,w in enumerate(st)}; N=len(st); A=[[Q(0)]*N for _ in range(N)]
    for w in st:
        for i in range(n):
            p,h=w[i],w[(i+1)%n]
            if p<h:
                y=list(w); y[i],y[(i+1)%n]=h,p; r=x[p]+v[h]; A[ix[w]][ix[w]]-=r; A[ix[rot(tuple(y))]][ix[w]]+=r
    # solve A psi = 0 with psi[id] fixed
    idv=Q(1)
    for p in range(1,n+1):
        for h in range(p+1,n+1): idv*=(x[p]+v[h])**(h-p-1) if h-p-1>0 else 1
    k=ix[tuple(range(1,n+1))]; B=[[A[i][j] for j in range(N) if j!=k]+[-A[i][k]*idv] for i in range(N) if i!=k]; M=N-1
    for c in range(M):
        p=next(i for i in range(c,M) if B[i][c]!=0); B[c],B[p]=B[p],B[c]; d=B[c][c]; B[c]=[z/d for z in B[c]]
        for i in range(M):
            if i!=c and B[i][c]!=0: f=B[i][c]; B[i]=[a-f*b for a,b in zip(B[i],B[c])]
    sol=[B[i][M] for i in range(M)]; sol.insert(k,idv); return {w:sol[ix[w]] for w in st}
def eta(w,n,x,v):
    e=Q(1)
    for r in range(1,n-1):
        i=(w.index(r+1)+1)%n
        while w[i]!=r:
            if w[i]>r+1:
                for p in range(1,r+1): e*=x[p]+v[w[i]]
            i=(i+1)%n
    return e
def schubert(t,x,u):
    """S_t(x;-u) as the sum over reduced pipe dreams of prod (x_i+u_j) (Fomin-Kirillov, Bergeron-Billey, Knutson-Miller)."""
    N=len(t); cells=[(i,j) for i in range(1,N) for j in range(N-i,0,-1)]   # reading order: rows top to bottom, right to left
    L=sum(t[a]>t[b] for a in range(N) for b in range(a+1,N))
    @lru_cache(None)
    def go(c,perm,l):
        if c==len(cells): return Q(1) if perm==t else Q(0)
        i,j=cells[c]; s=go(c+1,perm,l)
        k=i+j-1
        if l<L and perm[k-1]<perm[k]:
            q=list(perm); q[k-1],q[k]=q[k],q[k-1]; s+=(x[i]+u[j])*go(c+1,tuple(q),l+1)
        return s
    return go(0,tuple(range(1,N+1)),0)
data=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'expansions.json')))
def check(n,ex,seeds):
    for seed in seeds:
        random.seed(100*n+seed); x={p:Q(random.randint(1,10**4)) for p in range(1,n+1)}; u={k:Q(random.randint(1,10**4)) for k in range(1,n+1)}
        v={h:u[n+1-h] for h in range(1,n+1)}; psi=stationary(n,x,v)
        for name in ex:
            w=tuple(map(int,name)); tot=Q(0)
            for c,L,t in ex[name]:
                assert c>0 and all(p>=1 and k>=1 and p+k<=n for p,k in L) and sorted(map(int,t))==list(range(1,n+1))
                z=Q(c)*schubert(tuple(map(int,t)),x,u)
                for p,k in L: z*=x[p]+u[k]
                tot+=z
            assert tot*eta(w,n,x,v)==psi[w],(n,w,seed)
    print('n=%d: all %d listed states agree with the stationary distribution at %d random parameter point(s); every linear factor is a jump rate'%(n,len(ex),len(seeds)),flush=True)
if __name__=='__main__':
    todo=sys.argv[1:] or ['4','5','6']     # optional arguments: which n
    for key in data:
        n=int(key.split()[0])
        if str(n) not in todo: continue
        if n<6: assert len(data[key])==len(states(n))
        check(n,data[key],range({4:20,5:6,6:2}[n]))
