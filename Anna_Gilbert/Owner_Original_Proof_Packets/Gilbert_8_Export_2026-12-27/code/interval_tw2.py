"""Exact minimum-cardinality MR and IOMR on simple graphs of treewidth <=2.

Use solve_graph(G, io=True) with positive integer edge attribute 'weight'.
Result: a support (set of frozenset endpoints) and one repaired edge weighting.
The table for budget c is a union of CLOSED intervals of terminal distances.
"""
from dataclasses import dataclass
from math import inf
import networkx as nx


def union(pieces):
    out = []
    for a, b in sorted(pieces):
        if a > b:
            continue
        if not out or a > out[-1][1]:
            out.append((a,b))
        elif b > out[-1][1]:
            out[-1] = (out[-1][0],b)
    return out


def combine_interval(a,b,op):
    l,u = a
    r,v = b
    if op == 'P':
        return max(l,r), min(u,v)
    return max(0,0 if v==inf else l-v,0 if u==inf else r-u), (inf if inf in (u,v) else u+v)


def at(F,c):
    return F[min(c,len(F)-1)]


def pairs(F,G,c):
    # At most c changes. Each child's last stored layer persists thereafter.
    for i in range(max(0,c-len(G)+1),min(c,len(F)-1)+1):
        for a in F[i]:
            for b in G[c-i]:
                yield i, a, b


def merge(F,G,op):
    layers=[]
    for c in range(len(F)+len(G)-1):
        Z=union(combine_interval(a,b,op) for _,a,b in pairs(F,G,c))
        layers.append(Z)
        if Z == [(0,inf)]:
            break
    return layers


@dataclass
class Node:
    kind: str
    table: list
    edge: object = None
    weight: object = None
    children: tuple = ()


def leaf(e,w,io):
    return Node('E',[[(w,w)],[(w if io else 0,inf)]],e,w)


def join(A,B,op):
    return Node(op,merge(A.table,B.table,op),children=(A,B))


def recover(root, budget, target):
    """A top-down witness, avoiding stored back pointers across merged intervals."""
    out = {}
    stack = [(root,budget,target)]
    while stack:
        p,c,z = stack.pop()
        if p.kind == 'E':
            out[p.edge] = z
            continue
        a,b = p.children
        for i, I, J in pairs(a.table,b.table,c):
            low,high=combine_interval(I,J,p.kind)
            if low <= z <= high:
                if p.kind == 'P':
                    x=y=z
                else:
                    x=max(I[0],0 if J[1]==inf else z-J[1],J[0]-z)
                    y=max(J[0],abs(x-z))
                    assert x<=I[1] and y<=J[1] and abs(x-y)<=z<=x+y
                stack.extend([(a,i,x),(b,c-i,y)])
                break
        else:
            raise AssertionError('no predecessor')
    return out


def block_tree(G, edges, io):
    """Suppress degree-two vertices, merging parallel edges on creation."""
    H=nx.Graph()
    for u,v in edges:
        w=G[u][v]['weight']
        H.add_edge(u,v,node=leaf(frozenset((u,v)),w,io))
    pending=[x for x in H if H.degree[x]==2]
    while len(H)>2:
        if not pending:
            raise ValueError('Input has treewidth greater than two')
        x=pending.pop()
        if x not in H or H.degree[x]!=2:
            continue
        u,v=H[x]
        N=join(H[u][x]['node'],H[v][x]['node'],'S')
        H.remove_node(x)
        if H.has_edge(u,v):
            N=join(H[u][v]['node'],N,'P')
        H.add_edge(u,v,node=N)
        pending.extend([u,v])
    u,v=H
    return H[u][v]['node']


def solve_graph(G,io=True):
    if G.is_directed() or G.is_multigraph() or nx.number_of_selfloops(G):
        raise ValueError('Expected a simple undirected graph')
    W={frozenset((x,y)):w for x,y,w in G.edges(data='weight')}
    if any(not isinstance(w,int) or w<=0 for w in W.values()):
        raise ValueError('Expected positive Python integer weights')
    repaired={}
    for edges in nx.biconnected_component_edges(G):
        root=block_tree(G,edges,io)
        c=next(i for i,row in enumerate(root.table) if row)
        out=recover(root,c,root.table[c][0][0])
        # Truncating the pseudometric from below at 1 on distinct vertices
        # preserves integer fixed weights and the triangle inequalities.
        repaired.update((e,max(1,x)) for e,x in out.items())
    assert set(repaired)==set(W)
    return {e for e in W if W[e]!=repaired[e]},repaired
