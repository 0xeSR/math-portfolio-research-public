"""Counterexample family G_k to [FGRSV20] Theorem 6.7 (Algorithm 4).
Blocks i=1..k from s to m, all of length B=2k-1: an entrance path of length 1+2(k-i) then i-1 diamonds
(block i has 2^(i-1) s-m paths). Stage 2: m-xA-t and m-xB-t. M pendant copies: a_j-s (1), t-b_j (1),
a_j-b_j (L+3) with L=B+2 = dist(s,t). All other weights 1. Exact integer arithmetic throughout."""
import sys, itertools, networkx as nx
def build(k, M):
    G=nx.Graph(); B=2*k-1; ent={}
    for i in range(1,k+1):
        prev='s'; P=1+2*(k-i); ent[i]=[]
        for p in range(P):
            v=('m' if (p==P-1 and i==1) else ('e',i,p)); G.add_edge(prev,v,w=1); ent[i].append(frozenset((prev,v))); prev=v
        for q in range(i-1):
            end='m' if q==i-2 else ('c',i,q)
            for side in 'xy':
                mid=('d',i,q,side); G.add_edge(prev,mid,w=1); G.add_edge(mid,end,w=1)
            prev=end
    for x in ('xA','xB'): G.add_edge('m',x,w=1); G.add_edge(x,'t',w=1)
    L=B+2
    for j in range(M):
        G.add_edge(('a',j),'s',w=1); G.add_edge('t',('b',j),w=1); G.add_edge(('a',j),('b',j),w=L+3)
    return G, ent
def sp_counts(G, src):
    d=nx.single_source_dijkstra_path_length(G,src,weight='w'); order=sorted(d,key=d.get); cnt={src:1}
    for v in order:
        if v==src: continue
        cnt[v]=sum(cnt[u] for u in G[v] if u in d and d[u]+G[u][v]['w']==d[v])
    return d,cnt
def alg4_counts(G):
    """delta(G) and count(e) = N_h(e,delta)+N_l(e,delta), exact, via shortest-path counting."""
    D={}; C={}
    for v in G: D[v],C[v]=sp_counts(G,v)
    delta=max(G[a][b]['w']-D[a][b] for a,b in G.edges)
    if delta<=0: return delta,None
    cnt={frozenset(e):0 for e in G.edges}
    for a,b in G.edges:
        if G[a][b]['w']-D[a][b]!=delta: continue
        cnt[frozenset((a,b))]+=C[a][b]          # N_h
        for x,y in G.edges:
            if frozenset((x,y))==frozenset((a,b)): continue
            wxy=G[x][y]['w']
            for p,q in ((x,y),(y,x)):
                if q in D[a] and p in D[a] and D[a][p]+wxy+D[q][b]==D[a][b]:
                    cnt[frozenset((x,y))]+=C[a][p]*C[q][b]   # N_l
    return delta,cnt
def alg4(G):
    G=G.copy(); S=[]
    while True:
        delta,cnt=alg4_counts(G)
        if delta<=0: return S
        best=max(cnt.values()); f=[e for e,c in cnt.items() if c==best]
        S.append((tuple(f[0]),best,len(f))); G.remove_edge(*tuple(f[0]))
def cycles_info(G):
    defs=set(); broken=[]
    for cyc in nx.simple_cycles(G):
        es=[frozenset((cyc[i],cyc[(i+1)%len(cyc)])) for i in range(len(cyc))]
        ws=[G[tuple(e)[0]][tuple(e)[1]]['w'] for e in es]; dfc=2*max(ws)-sum(ws); defs.add(dfc)
        if dfc>0: broken.append((frozenset(es),dfc))
    return defs,broken
if __name__=='__main__':
    from ortools.sat.python import cp_model
    for k in range(2,int(sys.argv[1])+1):
        M=2; G,ent=build(k,M); n=G.number_of_nodes()
        S=alg4(G)
        line=f"k={k} n={n} m={G.number_of_edges()} Alg4 output size={len(S)}"
        if k<=int(sys.argv[2]):
            defs,broken=cycles_info(G)
            # brute-force check of the counts in round 1
            delta,cnt=alg4_counts(G); mx=max(d for _,d in broken)
            bf={e:0 for e in cnt}
            for es,dfc in broken:
                if dfc==mx:
                    for e in es: bf[e]+=1
            assert delta==mx and bf==cnt, "count mismatch"
            mdl=cp_model.CpModel(); x={e:mdl.NewBoolVar(str(i)) for i,e in enumerate(cnt)}
            for es,_ in broken: mdl.AddBoolOr([x[e] for e in es])
            mdl.Minimize(sum(x.values())); sv=cp_model.CpSolver(); sv.Solve(mdl)
            opt=int(sv.ObjectiveValue())
            line+=f" | all-cycle deficits={sorted(defs)} (kappa_all={len(defs)}), positive={sorted(d for d in defs if d>0)}, broken cycles={len(broken)}, OPT={opt}, counts verified by enumeration"
        print(line); sys.stdout.flush()
