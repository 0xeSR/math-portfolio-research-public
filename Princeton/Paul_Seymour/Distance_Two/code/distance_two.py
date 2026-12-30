"""2016-19. B = triple shift graph on [n], A=[n], (i,j,k) adjacent to a_j.
Check: G triangle-free, A stable and covering, and for every X the vertices of B at distance exactly 2 from X induce a bipartite graph."""
import itertools,random
from pysat.solvers import Glucose4
def build(n):
    B=list(itertools.combinations(range(n),3));adj={v:set() for v in B}
    for i,j,k in B:
        for l in range(k+1,n):adj[i,j,k].add((j,k,l));adj[j,k,l].add((i,j,k))
    for a in range(n):adj[a]=set()
    for v in B:adj[v].add(v[1]);adj[v[1]].add(v)
    return B,adj
def bip(S,adj):
    c={}
    for s in S:
        if s in c:continue
        c[s]=0;st=[s]
        while st:
            v=st.pop()
            for w in adj[v]:
                if w in S:
                    if w not in c:c[w]=1-c[v];st.append(w)
                    elif c[w]==c[v]:return False
    return True
def dist2(B,adj,X):
    X=set(X);N1=set(w for x in X for w in adj[x]);return {v for v in B if v not in N1 and adj[v]&N1}
def chi(B,adj):
    k=1
    while True:
        s=Glucose4();ix={v:i for i,v in enumerate(B)};V=lambda v,c:ix[v]*k+c+1
        for v in B:s.add_clause([V(v,c) for c in range(k)])
        for v in B:
            for w in adj[v]:
                if w in ix and v<w:
                    for c in range(k):s.add_clause([-V(v,c),-V(w,c)])
        r=s.solve();s.delete()
        if r:return k
        k+=1
for n in (5,7,9,11):
    B,adj=build(n);assert all(not(adj[u]&adj[v]) for u in adj for v in adj[u])
    Xs=itertools.chain.from_iterable(itertools.combinations(range(n),r) for r in range(n+1));c=0
    for X in Xs:
        assert bip(dist2(B,adj,X),adj);c+=1
    print("n",n,"|B|",len(B),"all",c,"sets X: distance-2 set bipartite; chi(B) =",chi(B,adj))
