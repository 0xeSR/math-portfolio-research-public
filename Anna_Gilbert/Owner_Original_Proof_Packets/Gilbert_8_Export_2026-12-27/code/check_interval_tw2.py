"""Deterministic regression and independent oracle checks for interval_tw2."""
import itertools, random
from math import inf
import networkx as nx
from interval_tw2 import solve_graph, merge, union, at, leaf
from sp_dp import random_sp, combine, INF
from profile_tools import D5
from tw3_partition import optimum


def compare(G):
    W={frozenset((x,y)):w for x,y,w in G.edges(data='weight')}
    for io in (False,True):
        S,out=solve_graph(G,io)
        exact=optimum(G,W,io,len(W))
        assert len(S)==exact,(S,exact,W)
        H=nx.Graph()
        for e,v in out.items():
            assert isinstance(v,int) and v>0 and (not io or v>=W[e])
            H.add_edge(*tuple(e),weight=v)
        d=dict(nx.all_pairs_dijkstra_path_length(H))
        assert all(d[x][y]==v for x,y,v in H.edges(data='weight'))


def potential(F,M):
    return sum(len(at(F,c)) for c in range(M))


def check_tree(t,io,M):
    if t.kind=='E':
        F=leaf(None,t.w,io).table
        return F,{0:[(t.w,t.w)],1:[(INF,t.w if io else -INF)]}
    F,P=check_tree(t.kids[0],io,M)
    for child in t.kids[1:]:
        G,Q=check_tree(child,io,M)
        H=merge(F,G,t.kind)
        assert potential(H,M)<=potential(F,M)+potential(G,M)
        P=combine(P,Q,t.kind,M)
        for c in range(M):
            intervals=union((max(0,r),d) for k,row in P.items() if k<=c for d,r in row)
            assert at(H,c)==intervals,(H,c,P)
        F=H
    return F,P


def arbitrary():
    # Six elementary cells: {0},(0,1),{1},(1,2),{2},(2,infty).
    # Endpoints cannot cost more than either adjacent open cell.
    M=3
    tables=[]
    for w in itertools.product(range(M+1),repeat=6):
        if w[0]>w[1] or w[2]>min(w[1],w[3]) or w[4]>min(w[3],w[5]):
            continue
        cells=[(0,0),(0,1),(1,1),(1,2),(2,2),(2,inf)]
        tables.append([union(x for x,y in zip(cells,w) if y<=c) for c in range(M+1)])
    for i,F in enumerate(tables):
        for G in tables[i:]:
            for op in ('S','P'):
                H=merge(F,G,op)
                assert potential(H,M)<=potential(F,M)+potential(G,M)
    print(len(tables),'abstract functions,',len(tables)*(len(tables)+1),'potential checks',flush=True)


def run():
    rng=random.Random(927)
    for j in range(120):
        z=None
        while z is None:
            z=random_sp(rng.randint(3,15),rng,rng.choice([5,100,2**100]))
        t,G,W=z
        for u,v in G.edges:
            G[u][v]['weight']=W[frozenset((u,v))]
        compare(G)
        for io in (False,True):
            check_tree(t,io,len(W)+1)
    print('120 SP expressions in both modes: all layers and exact optima agree',flush=True)
    count=0
    for g in nx.graph_atlas_g():
        if len(g)>6: break
        for u,v in g.edges: g[u][v]['weight']=rng.randint(1,200)
        if nx.approximation.treewidth_min_degree(g)[0]>2:
            try: solve_graph(g)
            except ValueError: continue
            raise AssertionError('width check')
        compare(g)
        count+=1
    print(count,'atlas graphs through six vertices: exact optima and repaired weights passed in both modes',flush=True)
    for n in (6,12,20):
        F,P=check_tree(D5(n),True,6*n+1)
        print('n',n,'frontier',len(P[n-1]),'merged components',len(at(F,n-1)),flush=True)
    arbitrary()
if __name__=='__main__': run()
