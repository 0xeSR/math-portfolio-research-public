"""Independent review of path_three.py (Astra): compare with my chain3 DP and with exact CP-SAT."""
import random, sys, networkx as nx
from path_three import solve_graph
from chain3 import run as chain_run, k4chain, to_graph
from tw3_partition import optimum
def rand_pw3(rng,steps,W,dens):
    G=nx.Graph(); bag=[0,1,2,3]; G.add_nodes_from(bag); bags=[set(bag)]; nxt=4
    for a in range(4):
        for b in range(a+1,4):
            if rng.random()<dens: G.add_edge(a,b,weight=rng.randint(1,W))
    for _ in range(steps):
        out=rng.randrange(4); bag=list(bag); bag[out]=nxt; G.add_node(nxt)
        for v in bag:
            if v!=nxt and rng.random()<dens: G.add_edge(v,nxt,weight=rng.randint(1,W))
        bags.append(set(bag)); nxt+=1
    G.remove_nodes_from([v for v in list(G) if G.degree(v)==0])
    keep=set(G); bags=[b&keep for b in bags]
    return G,[b for b in bags if b]
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); bad=0; n=0; cmp3=0
    # K4 chains: three methods
    while n<int(sys.argv[2]):
        L=rng.randint(1,6); pieces,ifs=k4chain(L,rng,rng.choice([5,20,1000]),p_drop=rng.choice([0,.3]),p_sub=0)
        Gw,W=to_graph(pieces); Gx=nx.Graph()
        for e,w in W.items(): a,b=tuple(e); Gx.add_edge(a,b,weight=w)
        V=sorted(Gx); bags=[set(x for x in range(k,k+4) if x in Gx) for k in range(0,max(V)-2)]
        for io in (False,True):
            a=len(solve_graph(Gx,bags,io)[0]); b=chain_run(pieces,ifs,io); c=optimum(Gw,W,io,Gw.number_of_edges())
            if not (a==b==c): bad+=1; print('MISMATCH K4 chain io=',io,a,b,c)
            cmp3+=1
        n+=1
    m2=0
    while m2<int(sys.argv[3]):
        G,bags=rand_pw3(rng,rng.randint(3,12),rng.choice([5,20,1000,2**20]),rng.choice([.5,.8,1.0]))
        if G.number_of_edges()<3 or G.number_of_edges()>30: continue
        W={frozenset((u,v)):w for u,v,w in G.edges(data='weight')}
        for io in (False,True):
            a=len(solve_graph(G,bags,io)[0]); c=optimum(G,W,io,G.number_of_edges())
            if a!=c: bad+=1; print('MISMATCH random pw3 io=',io,a,c)
        m2+=1
    print(f"K4 chains: {n} x 2 modes (Astra solver = my chain3 DP = CP-SAT); random width-3 bag graphs: {m2} x 2 modes (Astra solver = CP-SAT); mismatches={bad}")
    