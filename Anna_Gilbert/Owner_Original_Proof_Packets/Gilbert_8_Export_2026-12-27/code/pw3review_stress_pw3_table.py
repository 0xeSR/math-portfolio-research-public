"""Adversarial search on the size of Astra's normalized pathwidth-3 table (max table size at one cost)."""
import random, sys, time, copy, networkx as nx
from path_three import solve_graph
def build(spec):
    """spec: initial edges among 0..3 (dict pair->w) and steps: (out_position, {bag_index: weight})."""
    init,steps=spec; G=nx.Graph(); bag=[0,1,2,3]; G.add_nodes_from(bag); bags=[set(bag)]; nxt=4
    for (a,b),w in init.items(): G.add_edge(a,b,weight=w)
    for out,legs in steps:
        bag=list(bag); bag[out]=nxt; G.add_node(nxt)
        for k,w in legs.items():
            v=bag[k]
            if v!=nxt: G.add_edge(v,nxt,weight=w)
        bags.append(set(bag)); nxt+=1
    G.remove_nodes_from([v for v in list(G) if G.degree(v)==0]); keep=set(G)
    return G,[b&keep for b in bags if b&keep]
def score(spec,io):
    G,bags=build(spec)
    if G.number_of_edges()<2: return 0,0
    st=[]; solve_graph(G,bags,io,st); return max(st),G.number_of_edges()
def rstep(rng,W):
    out=rng.randrange(4); legs={k:rng.randint(1,W) for k in range(4) if k!=out and rng.random()<.8}
    return (out,legs)
def mutate(spec,rng,cap):
    init,steps=copy.deepcopy(spec); r=rng.random(); W=rng.choice([20,1000,10**6])
    if r<0.2 and len(steps)<cap: steps.insert(rng.randrange(len(steps)+1),rstep(rng,W))
    elif r<0.3 and len(steps)>2: steps.pop(rng.randrange(len(steps)))
    elif r<0.5: steps[rng.randrange(len(steps))]=rstep(rng,W)
    else:
        t=rng.randrange(len(steps)); out,legs=steps[t]
        if legs:
            k=rng.choice(list(legs)); legs[k]=max(1,legs[k]+rng.choice([-1,1])*rng.choice([1,5,50,500,5000])); steps[t]=(out,legs)
    return (init,steps)
if __name__=='__main__':
    io=sys.argv[4]=='IOMR'; rng=random.Random(int(sys.argv[1])); t0=time.time(); cap=int(sys.argv[3])
    spec=({(0,1):5,(1,2):7,(2,3):4,(0,3):9},[rstep(rng,100) for _ in range(8)]); cur=score(spec,io); best=cur
    while time.time()-t0<float(sys.argv[2]):
        s2=mutate(spec,rng,cap); sc=score(s2,io)
        if sc>=cur or rng.random()<0.03: spec,cur=s2,sc
        if sc[0]>best[0]:
            best=sc; import json; json.dump([[list(map(list,spec[0].keys())),list(spec[0].values())] if False else {f'{a},{b}':w for (a,b),w in s2[0].items()},[[o,{str(k):w for k,w in l.items()}] for o,l in s2[1]]],open(f'best_{sys.argv[4]}_{sys.argv[3]}_{sys.argv[1]}.json','w'))
            print(f"t={time.time()-t0:.0f}s best table at one cost: {sc[0]} (m={sc[1]})"); sys.stdout.flush()
    print(sys.argv[4],'final best (table size, m):',best)
    