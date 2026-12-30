"""Exact profile DP for MR / IOMR on chains of pieces glued along 3-vertex interfaces (pathwidth/treewidth 3).
State on interface I=(x0,x1,x2): cost, delta[pair] = prefix distance, lam[pair] = prefix demand
(lam(p,q) = max over prefix edges e=ab of w(e) - d_{H'-e}(a,p) - d_{H'-e}(q,b), both orientations).
A simple cycle meets the outside of a prefix in at most one segment when the interface has <= 3 vertices."""
import itertools, random, sys
import networkx as nx
INF=float('inf'); PAIRS=[(0,1),(0,2),(1,2)]
def fw(nodes,edges):
    idx={v:i for i,v in enumerate(nodes)}; n=len(nodes); D=[[INF]*n for _ in range(n)]
    for i in range(n): D[i][i]=0
    for a,b,w in edges:
        i,j=idx[a],idx[b]
        if w<D[i][j]: D[i][j]=D[j][i]=w
    for k in range(n):
        Dk=D[k]
        for i in range(n):
            dik=D[i][k]
            if dik==INF: continue
            Di=D[i]
            for j in range(n):
                v=dik+Dk[j]
                if v<Di[j]: Di[j]=v
    return idx,D
def step(state,I_old,I_new,piece,io):
    """state=(delta,lam) on I_old; piece=list of (a,b,w) edges; returns list of (extra_cost, (delta',lam')) for all
    deletion subsets that are internally feasible."""
    delta,lam=state
    nodes=sorted(set(I_old)|set(I_new)|{v for a,b,w in piece for v in (a,b)},key=str)
    virt=[(I_old[i],I_old[j],delta[k]) for k,(i,j) in enumerate(PAIRS) if delta[k]<INF]
    out=[]
    for mask in range(1<<len(piece)):
        kept=[e for t,e in enumerate(piece) if not mask>>t&1]; dele=[e for t,e in enumerate(piece) if mask>>t&1]
        idxQ,DQ=fw(nodes,kept+virt)          # new prefix distances
        idxP,DP=fw(nodes,kept)               # piece-only distances (outside of the old prefix)
        ok=True
        # old demands closed by piece-only paths between old interface vertices
        for k,(i,j) in enumerate(PAIRS):
            if lam[k]>-INF and DP[idxP[I_old[i]]][idxP[I_old[j]]]<lam[k]: ok=False;break
        if not ok: continue
        # piece edges: internal feasibility and demands
        newlam=[-INF]*3
        checked=kept+(dele if io else [])
        for e in checked:
            a,b,w=e
            rest=[f for f in kept if f is not e]
            idxE,DE=fw(nodes,rest+virt)
            if DE[idxE[a]][idxE[b]]<w: ok=False;break
            for k,(i,j) in enumerate(PAIRS):
                p,q=I_new[i],I_new[j]
                for u,v in ((a,b),(b,a)):
                    val=w-DE[idxE[u]][idxE[p]]-DE[idxE[q]][idxE[v]]
                    if val>newlam[k]: newlam[k]=val
        if not ok: continue
        # project old demands through piece-only paths
        for k,(i,j) in enumerate(PAIRS):
            p,q=I_new[i],I_new[j]
            for kk,(x,y) in enumerate(PAIRS):
                if lam[kk]==-INF: continue
                X,Y=I_old[x],I_old[y]
                for u,v in ((X,Y),(Y,X)):
                    val=lam[kk]-DP[idxP[u]][idxP[p]]-DP[idxP[v]][idxP[q]]
                    if val>newlam[k]: newlam[k]=val
        nd=tuple(DQ[idxQ[I_new[i]]][idxQ[I_new[j]]] for i,j in PAIRS)
        out.append((len(dele),(nd,tuple(newlam))))
    return out
def prune(F):
    G={}; allp=[]
    for c in sorted(F):
        pts=[]
        for st in F[c]:
            d,l=st
            if any(all(d2[t]>=d[t] for t in range(3)) and all(l2[t]<=l[t] for t in range(3)) and (d2,l2)!=(d,l) or ((d2,l2)==(d,l) and cc<c) for cc,(d2,l2) in allp): continue
            pts.append(st)
        pts=list(set(pts))
        # remove dominated within same cost
        keep=[p for p in pts if not any(q!=p and all(q[0][t]>=p[0][t] for t in range(3)) and all(q[1][t]<=p[1][t] for t in range(3)) for q in pts)]
        if keep: G[c]=keep; allp+=[(c,p) for p in keep]
    return G
def run(pieces,interfaces,io,stats=None):
    F={0:[((INF,INF,INF),(-INF,-INF,-INF))]}
    for t,piece in enumerate(pieces):
        H={}
        for c,sts in F.items():
            for st in sts:
                for dc,ns in step(st,interfaces[t],interfaces[t+1],piece,io):
                    H.setdefault(c+dc,[]).append(ns)
        F=prune(H)
        if stats is not None:
            stats.append(max(len(v) for v in F.values()))
    return min(F)
def k4chain(n,rng,W,p_drop=0.0,p_sub=0.0):
    """K4-chain: piece k adds vertex k+3 adjacent to k,k+1,k+2 (piece 0 also has triangle 0,1,2)."""
    pieces=[]; interfaces=[(0,1,2)]; cnt=[1000]
    def edge(a,b):
        if rng.random()<p_sub:
            cnt[0]+=1; x=cnt[0]; return [(a,x,rng.randint(1,W)),(x,b,rng.randint(1,W))]
        return [(a,b,rng.randint(1,W))]
    for k in range(n):
        v=k+3; es=[]
        if k==0:
            for a,b in ((0,1),(0,2),(1,2)): es+=edge(a,b)
        for a in (k,k+1,k+2):
            if rng.random()>=p_drop or a==k+2: es+=edge(a,v)
        pieces.append(es); interfaces.append((k+1,k+2,k+3))
    return pieces,interfaces
def to_graph(pieces):
    G=nx.Graph(); W={}
    for es in pieces:
        for a,b,w in es: G.add_edge(a,b); W[frozenset((a,b))]=w
    return G,W
if __name__=='__main__':
    from tw3_partition import optimum
    rng=random.Random(int(sys.argv[1])); bad=0; n=0
    while n<int(sys.argv[2]):
        L=rng.randint(1,6); pieces,ifs=k4chain(L,rng,rng.choice([5,20,1000]),p_drop=rng.choice([0,.3]),p_sub=rng.choice([0,.3]))
        G,W=to_graph(pieces)
        if G.number_of_edges()>26: continue
        for io in (False,True):
            dp=run(pieces,ifs,io); ex=optimum(G,W,io,G.number_of_edges())
            if dp!=ex:
                bad+=1; print('MISMATCH io=',io,dp,ex,pieces)
        n+=1
    print(f"{n} chains x 2 modes: DP vs exact mismatches = {bad}")
