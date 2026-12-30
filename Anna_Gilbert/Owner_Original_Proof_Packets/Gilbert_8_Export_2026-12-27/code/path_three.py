"""Normalized three-pair DP. See ../pathwidth_three.md.

solve_graph(G, bags, io) takes a simple graph with positive integer edge weights
in 'weight' and a supplied path decomposition of width <=3. It returns the
minimum support and repaired lengths, both keyed by frozensets of endpoints.
Only NetworkX is needed. Pair i is the pair opposite position i in a triple.
"""
from math import inf
from itertools import permutations
import networkx as nx

INITIAL = ((inf,)*3, (0,)*3)


def update(profile, action):
    """One upper bound, lower bound or slide. None means infeasible."""
    D,R = profile
    d,r = list(D),list(R)
    op,c,w = action
    a,b = (c+1)%3,(c+2)%3
    if op == 'upper':
        if w < R[c]:
            return None
        d[c] = min(D[c],w)
        for i,j in ((a,b),(b,a)):
            d[i] = min(D[i],inf if D[j]==inf else D[j]+w)
            r[i] = max(R[i],R[j]-w)
    elif op == 'lower':
        if w > D[c]:
            return None
        r[c] = max(R[c],w)
        for i,j in ((a,b),(b,a)):
            r[i] = max(R[i],0 if D[j]==inf else w-D[j])
    elif op in ('keep','loose','drop'):
        for i in (a,b):
            if op == 'keep':
                d[i] = inf if D[i]==inf else D[i]+w
                r[i] = max(0,R[i]-w,0 if D[i]==inf else w-D[i])
            else:
                d[i] = inf
                r[i] = max(0,0 if D[i]==inf else w-D[i]) if op=='loose' else 0
    else:
        raise ValueError(op)
    return tuple(d),tuple(r)


def dominated(p,q):
    return all(a<=b for a,b in zip(p[0],q[0])) and all(a>=b for a,b in zip(p[1],q[1]))


def prune(items):
    out = {}
    for p,s in items:
        if any(dominated(p,q) for q in out):
            continue
        for q in [q for q in out if dominated(q,p)]:
            del out[q]
        out[p] = s
    return out


def normalize_bags(G,bags):
    """Yield (triple, entering vertex, replaced position or None).

    The active bag is the triple plus the entering vertex. A vertex with
    no future use outside this bag is processed as a star if it leaves next.
    """
    live,seen=set(),set()
    slots=[object() for _ in range(4)]
    events=[]
    covered=set()
    for raw in bags:
        bag=set(raw)
        if len(bag)>4 or not bag.issubset(G) or (bag-live)&seen:
            raise ValueError('Invalid path decomposition')
        for u in list(live-bag):
            k=slots.index(u)
            slots[k]=object()
            events.append((tuple(slots),k))
        for v in bag-live:
            k=next(i for i,x in enumerate(slots) if x not in G)
            slots[k]=v
            events.append((tuple(slots),k))
            for x in slots:
                if G.has_edge(x,v):
                    covered.add(frozenset((x,v)))
        seen.update(bag)
        live=bag
    if seen!=set(G) or len(covered)!=G.number_of_edges():
        raise ValueError('Missing vertices or edges in decomposition')
    if not events:
        return
    I=[x for i,x in enumerate(events[0][0]) if i!=events[0][1]]
    for t,(B,k) in enumerate(events):
        X=B[k]
        j=events[t+1][1] if t+1<len(events) else k
        pos=None if j==k else I.index(B[j])
        yield tuple(I),X,pos
        if pos is not None:
            I[pos]=X


def choices(I,X,pos,W,io):
    """Generate a support increment and elementary actions for each local choice."""
    legs={i:frozenset((X,v)) for i,v in enumerate(I) if frozenset((X,v)) in W}
    for mask in range(1<<len(legs)):
        S=frozenset(e for j,e in enumerate(legs.values()) if mask>>j&1)
        upper={i:W[e] for i,e in legs.items() if e not in S}
        lower={i:W[e] for i,e in legs.items() if io or e not in S}
        ops=[]
        if pos is None:
            for i,j in permutations(range(3),2):
                c=3-i-j
                if i<j and i in upper and j in upper:
                    ops.append(('upper',c,upper[i]+upper[j]))
                if i in lower and j in upper and lower[i]>upper[j]:
                    ops.append(('lower',c,lower[i]-upper[j]))
        else:
            kind='keep' if pos in upper else 'loose' if pos in lower else 'drop'
            ops.append((kind,pos,lower.get(pos,0)))
            for i in legs:
                if i==pos:
                    continue
                if i in upper:
                    ops.append(('upper',3-i-pos,upper[i]))
                if i in lower:
                    ops.append(('lower',3-i-pos,lower[i]))
        yield S,ops


def solve_graph(G,bags,io=True,stats=None):
    if G.is_directed() or G.is_multigraph() or nx.number_of_selfloops(G):
        raise ValueError('Expected a simple undirected graph')
    W={frozenset((u,v)):w for u,v,w in G.edges(data='weight')}
    if any(not isinstance(w,int) or w<=0 for w in W.values()):
        raise ValueError('Expected positive Python integer weights')
    F={0:{INITIAL:frozenset()}}
    for I,X,pos in normalize_bags(G,bags):
        H={}
        for add,ops in choices(I,X,pos,W,io):
            for c,table in F.items():
                cur=table
                for op in ops:
                    cur=prune((q,s) for p,s in cur.items() if (q:=update(p,op)) is not None)
                    if not cur:
                        break
                if cur:
                    H.setdefault(c+len(add),[]).extend((p,s|add) for p,s in cur.items())
        F={c:prune(L) for c,L in H.items()}
        if stats is not None:
            stats.append(max(map(len,F.values())))
    S=next(iter(F[min(F)].values()))
    K=G.copy()
    K.remove_edges_from(tuple(e) for e in S)
    cap=1+sum(W.values())
    repaired=W.copy()
    for e in S:
        u,v=e
        repaired[e]=nx.single_source_dijkstra_path_length(K,u,weight='weight').get(v,cap)
    assert {e for e in W if W[e]!=repaired[e]}==set(S)
    return set(S),repaired
