#!/usr/bin/env python3
"""Independent direct finite field enumeration, exact rational weights."""
from itertools import product
from collections import defaultdict
from fractions import Fraction
from math import prod

def lt(u,v):return u[0]<v[0] and u[1]<v[1]
def ranks(success):
    d={}
    for v in sorted(success):d[v]=1+max((r for u,r in d.items() if lt(u,v)),default=0)
    return d

def transfer(X,Y,odds,L,k,K=frozenset()):
    L=dict(L); E=set()
    for v in odds:
        if v in L or v in K:continue
        below=[r for u,r in L.items() if lt(u,v)]
        above=[r for u,r in L.items() if lt(v,u)]
        if (k==1 or k-1 in below) and all(r<k for r in below) and all(r>k for r in above): E.add(v)
    cur={X+1:Fraction(1)}
    for y in range(1,Y+1):
        c=min((x for (x,yy),r in L.items() if yy==y and r==k+1),default=X+2)
        E_y={x for x,yy in E if yy==y}
        nxt=defaultdict(Fraction)
        for b,mass in cur.items():
            if b>=c:continue
            nxt[b]+=mass*(1+(odds[b,y] if b in E_y else 0))
            for j in E_y:
                if j>=b:continue
                nxt[j]+=mass*odds[j,y]*prod(1+odds[x,y] for x in E_y if j<x<=min(b,X))
        cur=nxt
    return sum(cur.values())

for X,Y in [(2,2),(3,3),(4,3)]:
    sites=list(product(range(1,X+1),range(1,Y+1)))
    odds={v:Fraction(2+i%5,3+(2*i)%7) for i,v in enumerate(sites)}
    groups=defaultdict(list)
    for bit in range(1<<len(sites)):
        s={v for i,v in enumerate(sites) if bit>>i&1}
        r=ranks(s); m=max(r.values(),default=0)
        for M in range(max(1,m),min(X,Y)+1):
            for k in range(1,M+1):
                L=tuple(sorted((v,t) for v,t in r.items() if t!=k))
                A=frozenset(v for v,t in r.items() if t==k)
                groups[M,k,L].append((A,prod(odds[v] for v in A)))
    checks=0
    for (M,k,L),completions in groups.items():
        assert transfer(X,Y,odds,L,k)==sum(w for A,w in completions),(X,Y,M,k,L)
        checks+=1
        for q in sites:
            Q=frozenset(v for v in sites if v[0]<=q[0] and v[1]<=q[1])
            actual=sum(w for A,w in completions if A.isdisjoint(Q))
            assert transfer(X,Y,odds,L,k,Q)==actual,(X,Y,M,k,L,q)
            checks+=1
    print(f'{X}x{Y}: {len(groups)} realizable cap/rank environments, {checks} exact transfer sums PASS')
