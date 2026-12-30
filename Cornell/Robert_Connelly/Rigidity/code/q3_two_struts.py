"""Question 3: struts 12 and 34, all other edges cables. Criterion: both linkages (13|24) and (14|23) by disjoint paths."""
import networkx as nx,numpy as np,itertools,random
R=random.Random(5);rng=np.random.default_rng(5)
def link(H,s,t,u,v):
    for P in nx.all_simple_paths(H.subgraph(set(H)-{u,v}),s,t):
        K=H.subgraph(set(H)-set(P))
        if nx.has_path(K,u,v):return True
    return False
def resp(H,w):
    n=len(H);L=np.zeros((n,n))
    for (a,b),c in w.items():L[a,b]-=c;L[b,a]-=c;L[a,a]+=c;L[b,b]+=c
    T=[0,1,2,3];I=list(range(4,n));return L,(L[np.ix_(T,T)]-(L[np.ix_(T,I)]@np.linalg.solve(L[np.ix_(I,I)],L[np.ix_(I,T)]) if I else 0))
cnt=dict(graphs=0,both=0,one=0,built=0,redundant=0,inf_rigid_among_redundant=0,all_nodes_distinct=0);worst=0
while cnt['graphs']<400:
    n=R.randint(5,9);G=nx.gnm_random_graph(n,R.randint(2*n-2,min(n*(n-1)//2,3*n)),seed=R.randrange(10**9))
    if not(G.has_edge(0,1) and G.has_edge(2,3)) or nx.node_connectivity(G)<3:continue
    cnt['graphs']+=1;H=G.copy();H.remove_edges_from([(0,1),(2,3)]);E=[tuple(sorted(e)) for e in H.edges]
    A=link(H,0,2,1,3);B=link(H,0,3,1,2);assert A or B
    g=lambda w:(lambda r:r[0,2]*r[1,3]-r[0,3]*r[1,2])(resp(H,w)[1])
    S=[{e:float(np.exp(rng.normal()*3)) for e in E} for _ in range(60)];v=[g(w) for w in S]
    if A!=B:
        cnt['one']+=1;assert all(x>0 for x in v) if A else all(x<0 for x in v);continue
    cnt['both']+=1
    # force both signs by weighting a forest of each type
    def forest(s,t,u,x):
        for P in nx.all_simple_paths(H.subgraph(set(H)-{u,x}),s,t):
            K=H.subgraph(set(H)-set(P))
            if nx.has_path(K,u,x):
                P2=nx.shortest_path(K,u,x);F=set(tuple(sorted(e)) for Q in(P,P2) for e in zip(Q,Q[1:]));D=set(P)|set(P2)
                while len(D)<len(H):
                    a,b=next((a,b) for a in D for b in H[a] if b not in D);F.add(tuple(sorted((a,b))));D.add(b)
                return F
    w1={e:1e4 if e in forest(0,2,1,3) else 1. for e in E};w2={e:1e4 if e in forest(0,3,1,2) else 1. for e in E}
    z={e:np.exp(.5*rng.normal()) for e in E};w1={e:w1[e]*z[e] for e in E};w2={e:w2[e]*z[e] for e in E}
    assert g(w1)>0>g(w2);lo,hi=0.,1.
    mixw=lambda t:{e:np.exp((1-t)*np.log(w1[e])+t*np.log(w2[e])) for e in E}
    for _ in range(80):
        m=(lo+hi)/2
        if g(mixw(m))>0:lo=m
        else:hi=m
    w=mixw(lo);L,r=resp(H,w);c=-r;l1=1.;l3=c[0,2];l4=c[0,3];l2=c[1,2]/l3  # lambda=(l1,l2,-l3,-l4)
    s=(l1+l2)/(l3+l4);# scale so that l1+l2=l3+l4 : lambda_i -> choose (x l1,x l2),(y l3,y l4), xy=1
    x=1/np.sqrt(s);y=1/x;lam=np.array([x*l1,x*l2,-y*l3,-y*l4]);assert abs(lam.sum())<1e-6*abs(lam).max()
    # points with sum lam_i p_i=0: crossing at origin
    P=np.array([[lam[1],0],[-lam[0],0],[0,-lam[3]],[0,lam[2]]]);P=P/abs(P).max()
    st12=c[0,1]+lam[0]*lam[1];st34=c[2,3]+lam[2]*lam[3];assert st12>0 and st34>0
    p=np.zeros((n,2));p[:4]=P
    if n>4:p[4:]=-np.linalg.solve(L[4:,4:],L[4:,:4]@P)
    O=L.copy()
    for a,b,q in((0,1,-st12),(2,3,-st34)):O[a,b]-=q;O[b,a]-=q;O[a,a]+=q;O[b,b]+=q
    scale=abs(O).max();err=abs(O@p).max()/scale;worst=max(worst,err);ev=np.linalg.eigvalsh(O)/scale;assert ev[0]>-1e-7;cnt['built']+=1
    A=[p[a]-p[b] for a,b in H.edges];X=np.cross(np.array(A),P[0]-P[1])*np.cross(np.array(A),P[2]-P[3]);assert abs(X).max()>1e-9  # a cable not parallel to either strut
    cnt['all_nodes_distinct']+=min(np.linalg.norm(p[a]-p[b]) for a in range(n) for b in range(a))>1e-9
    def sv(G,q):
        M=np.zeros((G.number_of_edges(),2*n))
        for k,(a,b) in enumerate(G.edges):M[k,2*a:2*a+2]=q[a]-q[b];M[k,2*b:2*b+2]=q[b]-q[a]
        u=np.linalg.svd(M,compute_uv=False);return u[2*n-4]/u[0] if len(u)>=2*n-3 else 0
    q=rng.normal(size=(n,2))
    if all(sv(nx.restricted_view(G,[],[e]),q)>1e-9 for e in list(G.edges)):
        cnt['redundant']+=1;cnt['inf_rigid_among_redundant']+=sv(G,p)>1e-11
print("two struts:",cnt,"largest equilibrium error %.1e"%worst)
