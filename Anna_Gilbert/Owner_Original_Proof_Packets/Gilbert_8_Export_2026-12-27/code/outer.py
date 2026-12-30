"""Outerplanar check: random 2-connected outerplanar graphs (outer cycle 0..n-1 + random non-crossing chords),
decomposed as P(root edge (0,n-1), series along the path) recursively. Checks:
 MR  : every finite frontier point has R = r + d in {2w(e)}, so |F(c)| <= #weights + 1
 IOMR: |V_R(P(e,K))| <= |V_R(K)| + 1 + (m(K)+1), and |F(c)| <= |V_R| + 1
 and the DP optimum equals the exact CP-SAT optimum."""
import random, sys
import networkx as nx
from sp_dp import combine, Node, INF
from tw3_partition import optimum
def rand_outer(n, rng, wmax, pchord):
    chords=set()
    def lam(a,b):
        if b-a<2: return
        k=a
        while k<b:
            j=rng.randint(k+1,b)
            if j-k>=2 and not (k==a and j==b) and rng.random()<pchord:
                chords.add((k,j)); lam(k,j)
            k=j
    lam(0,n-1)
    W={}
    for i in range(n-1): W[(i,i+1)]=rng.randint(1,wmax)
    W[(0,n-1)]=rng.randint(1,wmax)
    for c in chords: W[c]=rng.randint(1,wmax)
    return W,chords
def build(a,b,W,chords):
    """series decomposition of the path a..b with chords strictly inside [a,b]"""
    inner=[c for c in chords if a<=c[0] and c[1]<=b and c!=(a,b)]
    parts=[]; k=a
    while k<b:
        cov=[c for c in inner if c[0]==k]
        if cov:
            j=max(c[1] for c in cov)
            parts.append(Node('P',[Node('E',w=W[(k,j)]),build(k,j,W,chords)])); k=j
        else:
            parts.append(Node('E',w=W[(k,k+1)])); k+=1
    return parts[0] if len(parts)==1 else Node('S',parts)
bad={'MR_R':0,'IO_bound':0,'mismatch':0,'checked':0}; worst={'MR':0,'IOMR':0}
def walk(nd,mode,ws):
    if nd.kind=='E': return {0:[(nd.w,nd.w)],1:[(INF,-INF if mode=='MR' else nd.w)]},1,{2*nd.w}
    res=[walk(k,mode,ws) for k in nd.kids]; F=res[0][0]; m=sum(x[1] for x in res)
    for G2,_,_ in res[1:]: F=combine(F,G2,nd.kind,m)
    VR={r+d for P in F.values() for d,r in P if d<INF and r>-INF}
    if nd.kind == 'S':
        assert VR <= set.union(*(child[2] for child in res))
    else:
        assert nd.kind == 'P' and nd.kids[0].kind == 'E'
        w = nd.kids[0].w
        inherited = res[1][2] | {2*w}
        if mode == 'MR':
            assert VR <= inherited
        else:
            fresh = VR - inherited
            if len(fresh) > m: bad['IO_bound'] += 1
            assert len(fresh) <= m
    assert len(VR) <= m*(m+1)//2
    for c,P in F.items():
        fin=[p for p in P if p[0]<INF]
        if mode=='MR':
            if any(r+d not in ws for d,r in fin if r>-INF): bad['MR_R']+=1
            worst['MR']=max(worst['MR'],len(P)-len(ws)-1)
        else:
            worst['IOMR']=max(worst['IOMR'],len(fin)-len(VR))
    return F,m,VR
rng=random.Random(int(sys.argv[1]))
for T in range(int(sys.argv[2])):
    n=rng.randint(4,14); W,chords=rand_outer(n,rng,rng.choice([5,50,10**6,2**40]),0.6)
    K=build(0,n-1,W,chords); root=Node('P',[Node('E',w=W[(0,n-1)]),K])
    ws={2*w for w in W.values()}
    G=nx.Graph(); WW={}
    for (i,j),w in W.items(): G.add_edge(i,j); WW[frozenset((i,j))]=w
    assert nx.check_planarity(G)[0]
    for mode in ('MR','IOMR'):
        F,_,_=walk(root,mode,ws)
        if T<int(sys.argv[3]):
            dp=min(F); ex=optimum(G,WW,mode=='IOMR',G.number_of_edges()); bad['checked']+=1
            if dp!=ex: bad['mismatch']+=1; print("MISMATCH",mode,W)
print(bad, "max (|F(c)| - #weights - 1) for MR:",worst['MR']," max (#finite points - |V_R|) for IOMR:",worst['IOMR'])

assert not any(bad[k] for k in ('MR_R','IO_bound','mismatch'))
assert max(worst.values()) == 0
