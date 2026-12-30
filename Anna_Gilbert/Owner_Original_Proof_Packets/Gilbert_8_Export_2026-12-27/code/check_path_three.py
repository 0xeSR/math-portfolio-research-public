"""Comparison with CP-SAT and an independent direct shortest-path projection."""
from random import Random
from itertools import combinations, product
from math import inf
import networkx as nx
from path_three import solve_graph, update, INITIAL
from tw3_partition import optimum


def closure(n,upper,lower,triple):
    # Direct all-pairs projection. Every lower edge can be short-circuited
    # by a path using the prescribed boundary distance in either direction.
    d=[[0 if i==j else inf for j in range(n)] for i in range(n)]
    for i,j,w in upper:
        d[i][j]=d[j][i]=min(w,d[i][j])
    for k,i,j in product(range(n),repeat=3):
        d[i][j]=min(d[i][j],d[i][k]+d[k][j])
    if any(w>d[i][j] for i,j,w in lower):
        return None
    D=[]; R=[]
    for k in range(3):
        a,b=triple[(k+1)%3],triple[(k+2)%3]
        D.append(d[a][b])
        R.append(max([0]+[w-min(d[i][a]+d[j][b],d[i][b]+d[j][a]) for i,j,w in lower]))
    return tuple(D),tuple(R)


def check_ops():
    pairs=[(1,2),(0,2),(0,1)]
    tested=0
    for ds in product((1,2,3,inf),repeat=3):
        for rs in product(range(4),repeat=3):
            U=[(*e,w) for e,w in zip(pairs,ds)]
            L=[(*e,w) for e,w in zip(pairs,rs)]
            p=closure(3,U,L,[0,1,2])
            if p is None:
                continue
            for op in ('upper','lower','keep','loose','drop'):
                for w in (1,2,4,8):
                    # Symmetry under permutations makes position zero sufficient.
                    moving=op not in ('upper','lower')
                    edge=(0,3,w) if moving else (1,2,w)
                    ups=U+([edge] if op in ('upper','keep') else [])
                    lows=L+([edge] if op in ('lower','keep','loose') else [])
                    out=closure(4,ups,lows,[3 if moving else 0,1,2])
                    assert update(p,(op,0,w))==out,(p,op,w,out,update(p,(op,0,w)))
                    tested+=1
    print(tested,'single-step comparisons with direct four-vertex projection',flush=True)


def check_graph(G,bags,io):
    W={frozenset((a,b)):w for a,b,w in G.edges(data='weight')}
    stats=[]
    S,ans=solve_graph(G,bags,io,stats)
    k=optimum(G,W,io,len(W))
    assert len(S)==k,(bags,W,io,k,S)
    H=G.copy()
    for a,b in H.edges:
        e=frozenset((a,b))
        assert ans[e]>0 and (not io or ans[e]>=W[e])
        assert (ans[e]!=W[e])==(e in S)
        H[a][b]['weight']=ans[e]
    for u,v,w in H.edges(data='weight'):
        assert nx.dijkstra_path_length(H,u,v,weight='weight')==w
    return max(stats,default=0)


def random_chain(rng,n,alphabet):
    bag=list(range(4))
    G=nx.Graph()
    bags=[]
    for t in range(n):
        if t:
            bag[rng.choice([0,1,2,3,3])]=t+3
        bags.append(tuple(bag))
        G.add_nodes_from(bag)
        for a,b in combinations(bag,2):
            if not G.has_edge(a,b) and rng.random()<0.72:
                G.add_edge(a,b,weight=rng.choice(alphabet))
    return G,bags


def joint_trace():
    # Starts from the full box. A shared D and R switch twice, with
    # a third demand, then a moving slide making the third demand expire.
    p=INITIAL
    for action in [('upper',0,100),('lower',0,90),('lower',2,4),
                   ('upper',2,5),('keep',1,5),('keep',1,10),('keep',1,15),('upper',2,3)]:
        p=update(p,action)
        assert p
    assert p==((108,105,3),(82,85,0)),p
    print('Two joint switches with expiry and preserved D+R = 190',flush=True)


def stress():
    # The two signed traces really can move together for a long time.
    p=((5000,inf,inf),(4000,0,0))
    for t in range(1000):
        for _ in range(3):
            p=update(p,('keep',t%2,1)) if t else p
        p=update(p,('upper',2,1))
        i=1-t%2
        assert p[0][i]==5001+t and p[1][i]==3999-t,(t,p)
    print('1000 consecutive joint switches preserved D+R = 9000')
    from interval_tw2 import solve_graph as solve_tw
    G=nx.complete_graph(3)
    for a,b in G.edges:
        G[a][b]['weight']=(2**4096)*(5 if (a,b)==(0,1) else 1)
    for io in (False,True):
        assert len(solve_graph(G,[list(G)],io)[0])==1
        assert len(solve_tw(G,io)[0])==1
    print('Both algorithms passed a 4097+ bit triangle test in both modes')


if __name__=='__main__':
    check_ops()
    joint_trace()
    stress()
    rng=Random(252612)
    best=0
    for t in range(180):
        alphabet=rng.choice([[1,2,3,4],[1,1,9,10],[1,2**100,2**100+1,2**200],
                             [rng.randint(1,10**6) for _ in range(12)]])
        G,bags=random_chain(rng,rng.randint(1,9),alphabet)
        for io in (False,True):
            best=max(best,check_graph(G,bags,io))
    print('180 width-three decompositions x 2 modes passed vs CP-SAT, including repaired lengths')
    print('Largest normalized table at one cost in this sample:',best)
    G,bags=random_chain(Random(741),40,[1,2,5,9,17])
    for io in (False,True):
        largest=check_graph(G,bags,io)
        print('40 bags,',len(G),'vertices,',G.number_of_edges(),'edges,',
              'IOMR' if io else 'MR','passed vs CP-SAT, largest table',largest)
