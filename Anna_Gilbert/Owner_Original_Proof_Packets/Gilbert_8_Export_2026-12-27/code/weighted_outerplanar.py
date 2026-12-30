"""With binary edge COSTS (minimise total cost of modified edges), MR and IOMR are weakly NP-hard on outerplanar
graphs: Partition -> weighted metric repair, after Baier et al. (TALG 2010, Lemma 3.12).
Chain s=v0..vk=t; per item i: upper edge v_{i-1}v_i (weight 1, cost a_i) and lower 2-path through x_i (weights
K a_i + 1 each, cost M); heavy edge s-t (weight W = k + 2K B, cost M). Exact check by CP-SAT on all
broken cycles."""
import random, sys, itertools, networkx as nx
from ortools.sat.python import cp_model
def instance(a):
    k=len(a); B=sum(a)//2; K=4*k+4; M=sum(a)+1
    G=nx.Graph(); cost={}
    for i in range(1,k+1):
        G.add_edge(i-1,i,w=1); cost[frozenset((i-1,i))]=a[i-1]
        x=('x',i); G.add_edge(i-1,x,w=K*a[i-1]+1); G.add_edge(x,i,w=K*a[i-1]+1)
        cost[frozenset((i-1,x))]=M; cost[frozenset((x,i))]=M
    W=k+2*K*B   # an s-t path using the lower routes on a set J has length k + |J| + 2K sum_J a_j
    G.add_edge(0,k,w=W); cost[frozenset((0,k))]=M
    return G,cost,B
def solve(G,cost,io):
    br=[]
    for cyc in nx.simple_cycles(G):
        es=[frozenset((cyc[i],cyc[(i+1)%len(cyc)])) for i in range(len(cyc))]
        ws=[G[tuple(e)[0]][tuple(e)[1]]['w'] for e in es]
        if 2*max(ws)>sum(ws):
            h=es[ws.index(max(ws))]
            br.append([e for e in es if not (io and e==h)])
    m=cp_model.CpModel(); x={e:m.NewBoolVar('') for e in cost}
    for es in br: m.AddBoolOr([x[e] for e in es])
    m.Minimize(sum(cost[e]*x[e] for e in cost)); s=cp_model.CpSolver(); s.Solve(m); return int(round(s.ObjectiveValue())), len(br)
rng=random.Random(int(sys.argv[1])); bad=0; n=0; yes=0
while n<int(sys.argv[2]):
    k=rng.randint(2,6); a=[rng.randint(1,9) for _ in range(k)]
    if sum(a)%2: continue
    G,cost,B=instance(a); assert nx.check_planarity(G)[0]
    part=any(sum(c)==B for r in range(k+1) for c in itertools.combinations(a,r))
    for io in (False,True):
        opt,nb=solve(G,cost,io)
        ok=(opt==B)==part and opt>=B
        bad+=not ok
    n+=1; yes+=part
print(f"{n} Partition instances ({yes} yes): weighted MR/IOMR optimum = B iff yes, and >= B always; failures={bad}")
