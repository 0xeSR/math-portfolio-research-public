"""Directed multicut on a DAG -> metric repair with exactly one positive deficit value.
Layer the DAG (longest-path layering), subdivide arcs to span one layer, weight 1; for every pair (s_i,t_i)
and copy j: a_ij - s_i (1), t_i - b_ij (1), a_ij - b_ij (L_i + 3), L_i = layer(t_i) - layer(s_i).
Checks on random instances: every broken cycle has deficit 1; MR optimum (= min hitting set of broken
cycles, both with and without heavy edges allowed) equals the directed multicut optimum."""
import random, sys, networkx as nx
from ortools.sat.python import cp_model
def rand_dag(rng,n,p):
    D=nx.DiGraph(); D.add_nodes_from(range(n))
    for u in range(n):
        for v in range(u+1,n):
            if rng.random()<p: D.add_edge(u,v)
    return D
def reduce(D,pairs,M):
    lay={}
    for v in nx.topological_sort(D): lay[v]=max([lay[u]+1 for u in D.predecessors(v)],default=0)
    G=nx.Graph(); arcpieces={}
    for u,v in D.edges:
        prev=u; pieces=[]
        for s in range(1,lay[v]-lay[u]):
            x=('sub',u,v,s); G.add_edge(prev,x,w=1); pieces.append(frozenset((prev,x))); prev=x
        G.add_edge(prev,v,w=1); pieces.append(frozenset((prev,v))); arcpieces[(u,v)]=pieces
    heavy=set()
    for i,(s,t) in enumerate(pairs):
        L=lay[t]-lay[s]
        for j in range(M):
            a,b=('a',i,j),('b',i,j)
            G.add_edge(a,s,w=1); G.add_edge(t,b,w=1); G.add_edge(a,b,w=L+3); heavy.add(frozenset((a,b)))
    return G,arcpieces,heavy
def broken_cycles(G):
    out=[]
    for cyc in nx.simple_cycles(G):
        es=[frozenset((cyc[i],cyc[(i+1)%len(cyc)])) for i in range(len(cyc))]
        ws=[G[tuple(e)[0]][tuple(e)[1]]['w'] for e in es]; d=2*max(ws)-sum(ws)
        if d>0: out.append((es,d))
    return out
def hitting(G,sets,forbid=()):
    m=cp_model.CpModel(); x={frozenset(e):m.NewBoolVar('') for e in G.edges}
    for e in forbid: m.Add(x[e]==0)
    for es in sets: m.AddBoolOr([x[e] for e in es])
    m.Minimize(sum(x.values())); s=cp_model.CpSolver(); s.Solve(m); return int(round(s.ObjectiveValue()))
def multicut(D,pairs):
    m=cp_model.CpModel(); x={e:m.NewBoolVar('') for e in D.edges}
    for s,t in pairs:
        for P in nx.all_simple_paths(D,s,t):
            m.AddBoolOr([x[(P[i],P[i+1])] for i in range(len(P)-1)])
    m.Minimize(sum(x.values())); sv=cp_model.CpSolver(); sv.Solve(m); return int(round(sv.ObjectiveValue()))
rng=random.Random(int(sys.argv[1])); done=0; bad=0
while done<int(sys.argv[2]):
    n=rng.randint(4,7); D=rand_dag(rng,n,rng.choice([.35,.5])); 
    cand=[(u,v) for u in D for v in D if u!=v and nx.has_path(D,u,v)]
    if not cand: continue
    pairs=rng.sample(cand,min(len(cand),rng.randint(1,3)))
    G,ap,heavy=reduce(D,pairs,M=D.number_of_edges()+1)
    if G.number_of_edges()>60: continue
    br=broken_cycles(G); defs={d for _,d in br}
    mc=multicut(D,pairs); mr=hitting(G,[es for es,_ in br]); io=hitting(G,[es for es,_ in br],forbid=heavy)
    ok=(defs<= {1}) and mc==mr==io
    bad+=not ok; done+=1
    if not ok: print('FAIL',D.edges,pairs,defs,mc,mr,io)
print(f"{done} random DAG instances: broken-cycle deficits all equal 1, and multicut OPT = MR OPT = IOMR OPT: failures={bad}")
