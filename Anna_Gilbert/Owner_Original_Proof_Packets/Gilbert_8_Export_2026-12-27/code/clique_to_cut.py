"""Self-contained reduction Multicolored Clique -> length-bounded edge cut (parameter K = 2C(k,2)+k).
Undirected graph with integer lengths; 'hard' edges are uncuttable (K+1 parallel subdivided copies).
Gadget for colour pair (i,j), edges e_1..e_m between X_i and X_j:
  s=p_0 -e_1- p_1 ... -e_m- p_m = q_0 -f_1- q_1 ... -f_{m+1}- q_{m+1}=t     (soft, length 1)
  bypass p_{r-1}=p_r, hard, length 1+r;   jump p_{j-1}=q_j, hard, length J, j=1..m+1
  w_j = q_j, hard, length A-2j (j=1..m);  w_j = x, hard, length 1 for both ends x of e_j;  x - t soft, length 1.
Test: min cut with 'dist(s,t) > ell' has size <= K  iff there is a clique with one vertex per colour."""
import itertools, random, sys, networkx as nx
from ortools.sat.python import cp_model
def build(k,classes,E,m):
    A=20*(m+2)**2; ell=m+A+2           # s->q_j->w_j->x->t with j=r : m+r+j + A-2j + 2 = ell when j=r
    J=ell-m                            # s->p_{j-1}->q_j->t : (j-1)+J+(m+1-j) = ell
    G=nx.Graph(); soft=set()
    def add(u,v,l,so):
        assert not G.has_edge(u,v) or G[u][v]['l']<=l
        if not G.has_edge(u,v): G.add_edge(u,v,l=l)
        if so: soft.add(frozenset((u,v)))
    mid=itertools.count()
    def hard(u,v,l): x=('mid',next(mid)); G.add_edge(u,x,l=l-0.5); G.add_edge(x,v,l=0.5)
    for i,j in itertools.combinations(range(k),2):
        g=(i,j); p=lambda a:'s' if a==0 else (('p',g,a) if a<m else ('q',g,0)); q=lambda a:'t' if a==m+1 else ('q',g,a)
        for r in range(1,m+1): add(p(r-1),p(r),1,True); hard(p(r-1),p(r),1+r)
        for r in range(1,m+2): add(q(r-1),q(r),1,True); hard(p(r-1),q(r),J)
        for r,(x,y) in enumerate(E[g],1):
            hard(q(r),('w',g,r),A-2*r); hard(('w',g,r),('x',x),1); hard(('w',g,r),('x',y),1)
    for c in classes:
        for x in c: add(('x',x),'t',1,True)
    return G,soft,ell
def mincut_le(G,soft,ell,K):
    M=cp_model.CpModel(); v={e:M.NewBoolVar(str(i)) for i,e in enumerate(soft)}; M.Add(sum(v.values())<=K)
    while True:
        S=cp_model.CpSolver(); S.parameters.num_workers=4
        if S.Solve(M) not in (cp_model.OPTIMAL,cp_model.FEASIBLE): return None
        cut=[e for e in soft if S.Value(v[e])]; H=G.copy(); H.remove_edges_from(tuple(e) for e in cut); added=0
        while True:                       # add several violated short paths per round
            try: d,P=nx.single_source_dijkstra(H,'s','t',weight='l')
            except nx.NetworkXNoPath: break
            if d>ell: break
            es=[frozenset(z) for z in zip(P,P[1:]) if frozenset(z) in soft]
            if not es: return None
            M.AddBoolOr([v[e] for e in es]); added+=1; H.remove_edge(*tuple(es[0]))
        if not added: return cut
rng=random.Random(5); stat={}
for T in range(int(sys.argv[1])):
    k=4; sz=rng.choice([1,2,2,3]); classes=[[(c,a) for a in range(sz)] for c in range(k)]
    pr=rng.choice([.5,.65,.8]); E={}
    for i,j in itertools.combinations(range(k),2):
        E[i,j]=[(x,y) for x in classes[i] for y in classes[j] if rng.random()<pr] or [(classes[i][0],classes[j][0])]
    # equalize the numbers of edges per pair by repeating edges
    m=max(map(len,E.values()))
    for g in E: E[g]=(E[g]*m)[:m]
    clique=any(all((c[i],c[j]) in E[i,j] for i,j in E) for c in itertools.product(*classes))
    G,soft,ell=build(k,classes,E,m); K=k*(k-1)+k
    res=mincut_le(G,soft,ell,K) is not None
    stat[(clique,res)]=stat.get((clique,res),0)+1
    assert clique==res,(classes,E)
print("(clique exists, cut of size <=K exists): count ->",stat)
