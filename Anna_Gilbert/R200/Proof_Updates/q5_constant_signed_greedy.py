#!/usr/bin/env python3
"""Exact integer replay of the constant signed-deficit counterexample.
For every tested k, checks actual weighted graph shortest paths and optionally
all simple cycles. The manuscript proves the family for every integer k>=2.
"""
from collections import Counter
import argparse
from q5_greedy_counterexample import max_deficit_cycle_counts

def instance(k):
    assert k>=2
    s1,s2,a=0,1,2
    nextv=3
    edges={(s1,a):1,(s2,a):1}
    ends=[]
    branches={}
    for j in range(k):
        owned=set()
        def add(u,v):
            e=tuple(sorted((u,v)));edges[e]=1;owned.add(e)
        b=nextv;nextv+=1;add(a,b)
        for stage in range(k-1):
            c=nextv;nextv+=1
            x=nextv;nextv+=1;add(b,x);add(x,c)
            if stage<k-j-1:
                y=nextv;nextv+=1;add(b,y);add(y,c)
            b=c
        ends.append((b,owned))
        branches[j]=owned
    t=nextv;nextv+=1
    for b,owned in ends:
        e=tuple(sorted((b,t)));edges[e]=1;owned.add(e)
    H=[]
    L=2*k
    for s in (s1,s2):
        z=nextv;nextv+=1
        H.append((s,z));edges[s,z]=L+3;edges[t,z]=1
    return nextv,edges,H,branches,L

def all_cycle_deficits(N,edges):
    adj=[[] for _ in range(N)]
    for (u,v),w in edges.items():adj[u].append((v,w));adj[v].append((u,w))
    counts=Counter()
    # Unique representative: minimum vertex is start and first neighbor < last.
    for s in range(N):
        def dfs(u,first,path,total,mx):
            for v,w in adj[u]:
                if v==s:
                    if len(path)>=3 and first<u:
                        counts[2*max(mx,w)-total-w]+=1
                elif v>s and v not in path:
                    dfs(v,first,path+[v],total+w,max(mx,w))
        for v,w in adj[s]:
            if v>s:dfs(v,v,[s,v],w,w)
    return counts

def examine(k,exhaustive=False):
    N,E,H,branches,L=instance(k)
    initial=len(E)
    remaining=set(branches)
    if exhaustive:
        counts=all_cycle_deficits(N,E)
        assert set(counts)=={-2,2-2*L,1,-4}
        assert counts[1]==2*(2**k-1)
    chosen=[]
    while True:
        mx,C=max_deficit_cycle_counts(N,E,H)
        if not mx:break
        assert mx==1
        c=max(C.values());argmax=[e for e,v in C.items() if v==c]
        j=min(remaining)
        assert set(argmax)<=branches[j], (k,j,argmax)
        assert c==2**(k-j)
        f=min(argmax)
        chosen.append(f);del E[f];remaining.remove(j)
    assert len(chosen)==k and not remaining
    N,E,H,branches,L=instance(k)
    for e in ((0,2),(1,2)):del E[e]
    assert max_deficit_cycle_counts(N,E,H)[0]==0
    print(f"k={k:2d} vertices={N:3d} edges={initial:3d} signed deficits=4 optimum=2 greedy={len(chosen):2d} ratio={k}/2"+(" (all simple cycles checked)" if exhaustive else ""))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--max-k',type=int,default=15);p.add_argument('--exhaustive-max',type=int,default=6)
    a=p.parse_args()
    for k in range(2,a.max_k+1):examine(k,k<=a.exhaustive_max)
