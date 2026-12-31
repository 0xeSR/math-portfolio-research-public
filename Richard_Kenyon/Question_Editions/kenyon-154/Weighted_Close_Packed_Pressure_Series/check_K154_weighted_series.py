from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from math import comb
from random import Random

def graph(n, edges):
    adj=[{} for _ in range(n)]
    for a,b,w in edges: adj[a][b]=adj[b][a]=F(w)
    return adj

def poly(adj):
    @lru_cache(None)
    def P(mask):
        if not mask: return (F(1),)
        v=(mask&-mask).bit_length()-1
        rem=mask^(1<<v)
        out=list(P(rem))
        for u,w in adj[v].items():
            if rem>>u&1:
                sub=P(rem^(1<<u))
                out += [F(0)]*max(0, len(sub)+1-len(out))
                for i,a in enumerate(sub): out[i+1]+=w*a
        return tuple(out)
    return P

def val(p,t): return sum(a*t**i for i,a in enumerate(p))
def mul(a,b):
    out=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
      for j,y in enumerate(b):out[i+j]+=x*y
    return out

def power_sums(e, K):
    ps=[F(len(e)-1)]
    n=len(e)-1
    for k in range(1,K+1):
        v=sum((-1)**(j-1)*e[j]*ps[k-j] for j in range(1,min(n,k-1)+1))
        if k<=n:v+=(-1)**(k-1)*k*e[k]
        ps.append(v)
    return ps

def paths_moment(adj,k):
    @lru_cache(None)
    def walk(path, left):
        if left<len(path)-1: return F(0)
        if left==0: return F(len(path)==1)
        out=walk(path[:-1],left-1) if len(path)>1 else F(0)
        for w,wgt in adj[path[-1]].items():
            if w not in path:out+=wgt*walk(path+(w,),left-1)
        return out
    return sum(walk((v,),2*k) for v in range(len(adj)))/len(adj)

def tests():
    rng=Random(4171653); correlations=0; symmetric=0; momentchecks=0; coefficientchecks=0
    for a,b in [(2,2),(2,3),(3,3),(3,4)]:
      for _ in range(60):
        edges=[(i,a+j,F(rng.randint(1,7),rng.randint(1,5))) for i in range(a) for j in range(b) if rng.random()<.72]
        full=(1<<(a+b))-1; P=poly(graph(a+b,edges))
        for i in range(a):
          for j in range(a,a+b):
            l=mul(P(full),P(full^(1<<i)^(1<<j)));r=mul(P(full^(1<<i)),P(full^(1<<j)))
            l += [F(0)]*max(0,len(r)-len(l));r += [F(0)]*max(0,len(l)-len(r))
            assert all(x>=y for x,y in zip(l,r));correlations+=1
    for n in [2,3,4,5]:
      for _ in range(12):
        shifts=rng.sample(range(n),rng.randint(1,n));weights={s:F(rng.randint(1,6),rng.randint(1,5)) for s in shifts}
        edges=[(i,n+(i+s)%n,w) for i in range(n) for s,w in weights.items()]
        adj=graph(2*n,edges); P=poly(adj); full=(1<<(2*n))-1; e=P(full); assert len(e)==n+1 and e[-1]>0
        D=sum(weights.values()); A=len(weights)**2*max(weights.values())
        for t in map(F,['1/100','1/3','2','5','100','1000']):
          q=val(e,t);m=val(P(full^1),t)/q
          assert all(val(P(full^(1<<v)),t)/q==m for v in range(2*n))
          p=sum(i*ei*t**i for i,ei in enumerate(e))/(n*q)
          assert p==1-m and t*D*m*m<=p
          symmetric+=1
        K=7;ps=power_sums(e,K);mom=[paths_moment(adj,k) for k in range(K+1)]
        for x,y in zip(ps,mom): assert x/n==y;momentchecks+=1
        ak=[sum((-1)**j*comb(k,j)*mom[j]/A**j for j in range(k+1)) for k in range(K+1)]
        assert all(F(0)<=x<=F(1) for x in ak)
        assert all(x>=y for x,y in zip(ak,ak[1:])); coefficientchecks+=K+1
    print('weighted opposite-class exact polynomial checks:',correlations)
    print('weighted balanced-transitive exact activity inequalities:',symmetric)
    print('matching polynomial Newton vs path-tree moment checks:',momentchecks)
    print('series coefficient positivity/monotonicity checks:',coefficientchecks)
if __name__=='__main__':tests()
