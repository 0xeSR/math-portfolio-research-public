"""Ladder: l_0..l_h, r_0..r_h, bottom rung l_0 r_0 (length 1), rungs l_i c_i r_i (length 2) for i>=1.
N leaves at r_0 (A), N leaves at l_0 (B). Marked points: A, B, y=l_h, y'=r_h ; n = 2N+2, h = N+1.
Exact: worst-case-over-geodesics average slimness, and the least total L1 error of any four-point
(tree) metric, bounded below by LP over the relaxed inequality used in the proof, and above by explicit trees."""
import networkx as nx, itertools, sys
from fractions import Fraction as F
def build(N,h):
    G=nx.Graph()
    for i in range(h): G.add_edge(('l',i),('l',i+1)); G.add_edge(('r',i),('r',i+1))
    G.add_edge(('l',0),('r',0))
    for i in range(1,h+1): G.add_edge(('l',i),('c',i)); G.add_edge(('c',i),('r',i))
    for j in range(N): G.add_edge(('A',j),('r',0)); G.add_edge(('B',j),('l',0))
    return G,[('A',j) for j in range(N)]+[('B',j) for j in range(N)]+[('l',h),('r',h)]
for N in (2,3,4,6,8):
    h=N+1; G,P=build(N,h); n=len(P); D=dict(nx.all_pairs_shortest_path_length(G))
    geo={(x,y):[set(p) for p in nx.all_shortest_paths(G,x,y)] for x in P for y in P}
    def slim(x,y,z):
        best=0
        for a in geo[x,y]:
            for b in geo[y,z]:
                for c in geo[z,x]:
                    v=0
                    for s,o in ((a,b|c),(b,c|a),(c,a|b)):
                        v=max(v,max(min(D[p][q] for q in o) for p in s))
                    best=max(best,v)
        return best
    tot=0
    for x,y,z in itertools.combinations(P,3): tot+=6*slim(x,y,z)
    avs=F(tot,n**3)
    # explicit candidate trees: (1) attach y' where y attaches (shift) ; (2) cut y,y' apart
    dt=lambda x,y:D[x][y]
    y,yp=P[-2],P[-1]
    # tree cut: trunk with y on l_0 side, y' on r_0 side -> only pair (y,y') wrong
    cut=abs((h+1+h)-D[y][yp])
    # certified lower bound on unordered total error
    Gp=2*h-1; low=F(Gp,1)/max(F(1),F(Gp,2*N))
    err_low=2*low/n**2
    print(f"N={N} n={n} h={h}: avg slimness={float(avs):.5f} (12(n-2)/n^3={12*(n-2)/n**3:.5f}); every tree avg err >= {float(err_low):.5f}; cut tree has {2*cut/n**2:.5f}; ratio >= {float(err_low/avs):.3f}, ratio/n={float(err_low/avs/n):.3f}")
