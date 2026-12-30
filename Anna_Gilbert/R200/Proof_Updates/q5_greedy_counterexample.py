#!/usr/bin/env python3
"""Exact integer test of a family refuting positive-deficit greedy approximation.
Uses actual weighted undirected graphs and shortest-path multiplicities; no random sampling.
The accompanying symbolic proof establishes all k, not just the tested instances.
"""
from heapq import heappush, heappop
from collections import defaultdict
import argparse

def instance(k):
    # Topologically indexed base DAG; all intermediates created before final t.
    arcs = [(0,2),(1,2)] # s1,s2,a
    nextv=3
    ends=[]
    for j in range(k):
        start=nextv; nextv+=1
        arcs.append((2,start))
        b=start
        for _ in range(k-j-1):
            x,y,c=nextv,nextv+1,nextv+2
            nextv+=3
            arcs.extend(((b,x),(b,y),(x,c),(y,c)))
            b=c
        ends.append(b)
    t=nextv; n=t+1
    arcs.extend((b,t) for b in ends)
    m=len(arcs)
    edges={tuple(sorted((u,v))):v-u for u,v in arcs}
    heavy=[]
    for s in [0,1]:
        for c in range(m+1):
            z=n+len(heavy)
            e=(s,z)
            heavy.append(e)
            edges[e]=n-s+1
            edges[(t,z)]=n-t
    return n+len(heavy),edges,heavy,t,m

def adjlist(N,edges):
    adj=[[] for _ in range(N)]
    for (x,y),w in edges.items():
        adj[x].append((y,w));adj[y].append((x,w))
    return adj

def sssp(adj,s):
    d=[None]*len(adj); cnt=[0]*len(adj)
    d[s]=0;cnt[s]=1; Q=[(0,s)]
    while Q:
        du,u=heappop(Q)
        if d[u]!=du:continue
        for v,w in adj[u]:
            nd=du+w
            if d[v] is None or nd<d[v]:
                d[v]=nd;cnt[v]=cnt[u];heappush(Q,(nd,v))
            elif nd==d[v]:cnt[v]+=cnt[u]
    return d,cnt

def max_deficit_cycle_counts(N,edges,heavy):
    A=adjlist(N,edges)
    # All nonheavy edge lengths equal rank differences; theorem excludes broken
    # cycles with nonheavy heavyweight. Compute actual shortest paths exactly
    # for remaining heavy edges, and count all edges on maximum-deficit cycles.
    cache={s:sssp(A,s) for s in (0,1)}
    mx=0; hs=[]
    for s,z in heavy:
        if (s,z) not in edges:continue
        d,c=cache[s]; delta=edges[s,z]-d[z] if d[z] is not None else 0
        if delta>mx:mx=delta;hs=[]
        if delta==mx and delta>0:hs.append((s,z))
    if mx==0:return 0,{}
    counts=defaultdict(int)
    for s,z in hs:
        ds,cs=cache[s]; dz,cz=sssp(A,z)
        D=ds[z]
        counts[s,z]+=cs[z]
        for (x,y),w in edges.items():
            if None not in (ds[x],dz[y]) and ds[x]+w+dz[y]==D:
                counts[x,y]+=cs[x]*cz[y]
            if None not in (ds[y],dz[x]) and ds[y]+w+dz[x]==D:
                counts[x,y]+=cs[y]*cz[x]
    return mx,dict(counts)

def examine(k):
    N,E,H,t,m=instance(k); initial=len(E)
    chosen=[]
    while True:
        mx,C=max_deficit_cycle_counts(N,E,H)
        if not mx:break
        assert mx==1
        c=max(C.values()); argmax=[e for e,a in C.items() if a==c]
        assert all(e not in H and e not in [(0,2),(1,2)] and max(e)<=t for e in argmax)
        f=min(argmax)
        chosen.append(f);del E[f]
    assert len(chosen)==k, (k,chosen)
    # Exhibit support of size two.  No single edge can cut the two
    # demands when k>=2; the symbolically certified lower bound is in paper.
    N,E,H,t,m=instance(k)
    for e in ((0,2),(1,2)):del E[e]
    assert max_deficit_cycle_counts(N,E,H)[0]==0
    print(f"k={k:2d} vertices={N:4d} edges={initial:4d} optimum=2 greedy={len(chosen)} ratio={k}/2")
if __name__=='__main__':
    parser=argparse.ArgumentParser(); parser.add_argument('--max-k',type=int,default=7)
    for k in range(2,parser.parse_args().max_k+1):examine(k)
