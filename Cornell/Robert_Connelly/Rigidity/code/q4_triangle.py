"""Question 4: struts = a triangle, positive stresses elsewhere (Tutte). Super stable? infinitesimally rigid?"""
import networkx as nx,numpy as np,random
R=random.Random(7);rng=np.random.default_rng(7)
def rk(G,p):
    M=np.zeros((G.number_of_edges(),2*len(G)))
    for k,(a,b) in enumerate(G.edges):M[k,2*a:2*a+2]=p[a]-p[b];M[k,2*b:2*b+2]=p[b]-p[a]
    return np.linalg.matrix_rank(M,tol=1e-9*abs(M).max())
c=dict(graphs=0,redundant=0,superstable=0,infrigid=0,not_redundant_flexible=0);mn=9
while c['graphs']<400:
    n=R.randint(4,12);G=nx.gnm_random_graph(n,min(n*(n-1)//2,R.randint(2*n-2,2*n+4)),seed=R.randrange(10**9))
    if not all(G.has_edge(*e) for e in((0,1),(1,2),(0,2))) or nx.node_connectivity(G)<3:continue
    c['graphs']+=1;q=rng.normal(size=(n,2));full=2*n-3
    red=all(rk(nx.restricted_view(G,[],[e]),q)==full for e in list(G.edges));c['redundant']+=red
    L=np.zeros((n,n))
    for a,b in G.edges:
        if a<3 and b<3:continue
        w=np.exp(rng.normal());L[a,b]-=w;L[b,a]-=w;L[a,a]+=w;L[b,b]+=w
    p=np.zeros((n,2));p[:3]=[[0,0],[1,0],[.3,1]];p[3:]=-np.linalg.solve(L[3:,3:],L[3:,:3]@p[:3])
    r=L[:3,:3]-L[:3,3:]@np.linalg.solve(L[3:,3:],L[3:,:3]);O=L.copy();O[:3,:3]-=r;assert r[0,1]<0 and r[1,2]<0 and r[0,2]<0
    ev=np.linalg.eigvalsh(O);assert abs(O@p).max()<1e-8 and ev[0]>-1e-9 and ev[3]>1e-9;c['superstable']+=1;mn=min(mn,ev[3])
    ir=rk(G,p)==full
    if red:assert ir;c['infrigid']+=1
    elif not ir:c['not_redundant_flexible']+=1
print("triangle struts:",c)
