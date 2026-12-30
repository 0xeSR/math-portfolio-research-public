"""Question 3 corollary: 3-connected PLANAR G, disjoint edges 12,34: both linkages exist in G-{12,34} iff the edges share no face.
Also: small cases, all 3-connected graphs with n<=6 (atlas), counts of pairs that fail."""
import networkx as nx,itertools,random
from networkx.generators.atlas import graph_atlas_g
def link(H,s,t,u,v):
    for P in nx.all_simple_paths(H.subgraph(set(H)-{u,v}),s,t):
        if nx.has_path(H.subgraph(set(H)-set(P)),u,v):return True
    return False
def works(G,a,b):
    H=G.copy();H.remove_edges_from([a,b]);(x,y),(u,v)=a,b
    return link(H,x,u,y,v) and link(H,x,v,y,u)
def faces(G):
    ok,E=nx.check_planarity(G)
    if not ok:return None
    seen=set();F=[]
    for u,v in E.edges:
        if (u,v) not in seen:
            f=E.traverse_face(u,v,seen);F.append({frozenset(e) for e in zip(f,f[1:]+f[:1])})
    return F
def pairs(G):return [(a,b) for a,b in itertools.combinations(G.edges,2) if not set(a)&set(b)]
c=dict(planar=0,pairs=0,fail=0,nonplanar=0,np_pairs=0,np_fail=0)
Gs=[G for G in graph_atlas_g() if len(G)>=4 and nx.node_connectivity(G)>=3]
R=random.Random(1)
while len(Gs)<700:
    n=R.randint(8,10);G=nx.gnm_random_graph(n,R.randint(3*n//2+1,2*n+2),seed=R.randrange(10**9))
    if nx.node_connectivity(G)>=3:Gs.append(G)
for G in Gs:
    F=faces(G);k='planar' if F else 'nonplanar';c[k]+=1
    for a,b in pairs(G):
        w=works(G,a,b)
        if F:
            share=any(frozenset(a) in f and frozenset(b) in f for f in F);c['pairs']+=1;c['fail']+=not w;assert w==(not share),(G.edges,a,b)
        else:
            c['np_pairs']+=1;c['np_fail']+=not w
            if not w and len(G)>=5 and nx.node_connectivity(G)>=4:raise SystemExit("4-connected nonplanar failure %s %s %s"%(G.edges,a,b))
print(c)
