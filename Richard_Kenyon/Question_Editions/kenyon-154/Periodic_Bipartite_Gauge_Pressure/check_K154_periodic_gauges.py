from fractions import Fraction as F
from itertools import permutations
from collections import defaultdict
from functools import lru_cache
from random import Random
from math import log,sqrt
import numpy as np
from scipy.linalg import null_space
from scipy.optimize import minimize
from scipy.special import logsumexp

def lift(r, N, edges):
    m=2*r; adj=[{} for _ in range(m*N)]
    for x in range(N):
      for i,j,s,w in edges:
        u=x*m+i;v=(x+s)%N*m+r+j
        # If a small N identifies parallel edge types, summing weights is correct for the partition function.
        adj[u][v]=adj[u].get(v,F(0))+w
        adj[v][u]=adj[v].get(u,F(0))+w
    return adj

def patterns(adj,m):
    @lru_cache(None)
    def count(mask):
        if not mask:return {(0,)*m:F(1)}
        v=(mask&-mask).bit_length()-1; rem=mask^(1<<v)
        acc=defaultdict(F,count(rem))
        for u,w in adj[v].items():
          if rem>>u&1:
            for counts,val in count(rem^(1<<u)).items():
                cs=list(counts);cs[v%m]+=1;cs[u%m]+=1
                acc[tuple(cs)]+=w*val
        return acc
    return count((1<<len(adj))-1)

def support(r, edges):
    typ={(i,j) for i,j,s,w in edges}; yes=set()
    for p in permutations(range(r)):
        if all((i,j) in typ for i,j in enumerate(p)):yes.update(enumerate(p))
    return [e for e in edges if e[:2] in yes]

def tests():
    rng=Random(123547902)
    projections=0; gauge_exact=0; optnum=0
    for r in [2,3]:
      for trial in range(15):
        m=2*r;N=2
        edges=[(i,j,rng.randint(0,N-1),F(rng.randint(1,7),rng.randint(1,5))) for i in range(r) for j in range(r) if i==j or rng.random()<.65]
        allowed=support(r,edges)
        allpat=patterns(lift(r,N,edges),m); pat=patterns(lift(r,N,allowed),m)
        pm=pat[(N,)*m]; assert pm==allpat[(N,)*m]>0; projections+=1
        z=[F(rng.randint(1,5),rng.randint(1,4)) for _ in range(m-1)];prod=F(1)
        for zi in z:prod*=zi
        z.append(1/prod)
        e2=[(i,j,s,w*z[i]*z[r+j]) for i,j,s,w in allowed]
        assert patterns(lift(r,N,e2),m)[(N,)*m]==pm; gauge_exact+=1
        sums=np.array(list(pat.keys()),float); logs=np.array([log(float(v)) for v in pat.values()]); n= len(lift(r,N,allowed));
        edge_rows=np.array([[float(k==i or k==r+j) for k in range(m)] for i,j,s,w in allowed]); S=null_space(np.ones((1,m))); _,sing,Vh=np.linalg.svd(edge_rows@S,full_matrices=False); rank=(sing>1e-9).sum();basis=S@Vh[:rank].T
        c=np.prod([float(w) for i,j,s,w in edges if i==j])**(1/r)
        for t in [0.1,1.,10.,100.]:
          ll=logs+sums.sum(axis=1)/2*log(t)
          def fun(x):
            a=basis@x; v=ll+sums@a; norm=logsumexp(v); dist=np.exp(v-norm); matched=dist@sums/N
            return norm/n,basis.T@matched/m
          if rank:
            res=minimize(fun,np.zeros(rank),jac=True,method='BFGS', options={'gtol':1e-10}); a=basis@res.x
          else:a=np.zeros(m)
          v=ll+sums@a;norm=logsumexp(v);dist=np.exp(v-norm);matched=dist@sums/N; q=1-matched.mean()
          assert np.max(np.abs(matched-matched.mean()))<1e-6
          assert c*t*q*q<=1-q+1e-7
          gap=norm/n-log(t)/2-log(float(pm))/n
          assert -1e-8<=gap<=1/sqrt(c*t)+1e-8
          optnum+=1
    print('exact finite torus perfect partition pruning checks:',projections)
    print('exact finite periodic rational gauge invariance checks:',gauge_exact)
    print('numerical optimizer stationarity/activity/zero-monomer gap diagnostics:',optnum)
if __name__=='__main__':tests()
