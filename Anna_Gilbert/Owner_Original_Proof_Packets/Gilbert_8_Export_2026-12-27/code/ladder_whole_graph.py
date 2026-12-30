"""Whole-graph version: Delta=m^2, H=m^3, N=m^5 leaves at each bottom corner, M=m^4 leaves at each top corner.
All vertices weighted uniformly. Sampled E slimness (random geodesics) and the proved lower bound on every tree's error."""
import random, sys, networkx as nx
from collections import deque
def graph(m):
    D,H=m*m,m**3; G=nx.Graph(); mid=[0]
    def path(u,v,L):
        prev=u
        for _ in range(L-1): mid[0]+=1; w=('z',mid[0]); G.add_edge(prev,w); prev=w
        G.add_edge(prev,v)
    for i in range(H): G.add_edge(('l',i),('l',i+1)); G.add_edge(('r',i),('r',i+1))
    path(('l',0),('r',0),D)
    for i in range(D,H+1,D): path(('l',i),('r',i),2*D)
    return G,D,H
def geod(G,x,y,rng):
    d={y:0}; q=deque([y])
    while q:
        u=q.popleft()
        if u==x: break
        for w in G[u]:
            if w not in d: d[w]=d[u]+1; q.append(w)
    # count geodesics for a uniform choice
    layer={x}; order=[x]; P=[x]; import functools
    cnt={y:1}
    for u in sorted((v for v in d if d[v]<=d[x]),key=lambda v:d[v]):
        if u!=y: cnt[u]=sum(cnt.get(w,0) for w in G[u] if d.get(w,9**9)==d[u]-1)
    while P[-1]!=y:
        c=[w for w in G[P[-1]] if d.get(w,9**9)==d[P[-1]]-1]; P.append(rng.choices(c,[cnt[w] for w in c])[0])
    return P
def slim(G,a,b,c):
    out=0
    for s,o in ((a,b+c),(b,c+a),(c,a+b)):
        dist={v:0 for v in o}; q=deque(o); need=set(s)-set(o)
        while need and q:
            u=q.popleft()
            for w in G[u]:
                if w not in dist:
                    dist[w]=dist[u]+1; q.append(w)
                    if w in need: need.discard(w); out=max(out,dist[w])
    return out
rng=random.Random(1)
for m in (2,3,4,5):
    G,D,H=graph(m); N,M=m**5,m**4; V=list(G.nodes); n=len(V)+2*N+2*M
    big=[('l',0),('r',0),('l',H),('r',H)]; wt=[N,N,M,M]
    # stratify: leaves are replaced by their attachment vertex (does not change slimness)
    def draw():
        t=rng.random()*n
        for b,w in zip(big,wt):
            if t<w: return b
            t-=w
        return rng.choice(V)
    T=1500; tot=0
    for _ in range(T):
        x,y,z=draw(),draw(),draw()
        tot+=slim(G,geod(G,x,y,rng),geod(G,y,z,rng),geod(G,z,x,rng))
    Gp=2*H-D; low=Gp/(n*n*(1/N**2+1/M**2+2*Gp/D/(N*M)))
    print(f"m={m} n={n} Delta={D} H={H}: sampled E slimness={tot/T:.3f}   every tree avg error >= {low:.3f}   ratio>={low/(tot/T):.3f}",flush=True)
