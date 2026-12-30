"""Check Q5 by exhaustive cycles on tiny graphs, then exact greedy counts on large DAGs."""
from collections import Counter
from itertools import combinations
import networkx as nx


def optimum(sets):
    universe = set().union(*sets)
    for k in range(len(universe) + 1):
        if any(all(s.intersection(x) for s in sets) for x in combinations(universe, k)):
            return k


def check(arcs, pairs, ranked=False):
    # The vertices 0,1,2,3 are already in topological order.
    base = nx.DiGraph()
    base.add_nodes_from(range(4))
    base.add_edges_from(arcs)
    g = nx.Graph()
    for u, v in arcs:
        g.add_edge(u, v, w=v-u)
    paths, predicted = [], set()
    for u, v in pairs:
        for j in range(len(arcs)+1):
            a = (u, v, j)
            heavy = 5-u if ranked else 5
            g.add_edge(u, a, w=heavy)
            g.add_edge(a, v, w=heavy-(v-u)-1)
            for p in nx.all_simple_paths(base, u, v):
                f = frozenset(frozenset(e) for e in zip(p, p[1:]))
                if not j:
                    paths.append(f)
                predicted.add((f | {frozenset([a, v])}, frozenset([a, u])))
    found = set()
    for cycle in nx.simple_cycles(g):
        edges = {frozenset((u,v)): g[u][v]['w']
                 for u,v in zip(cycle, cycle[1:]+cycle[:1])}
        h = max(edges, key=edges.get)
        delta = 2*edges[h] - sum(edges.values())
        if delta > 0:
            assert delta == 1
            found.add((frozenset(edges)-{h}, h))
    assert found == predicted
    assert optimum(paths) == optimum([p for p,h in found]) == optimum([p|{h} for p,h in found])
    return len(found)


def greedy(k):
    # Two incoming choices, k entrances to a shared chain with 3**i paths apiece.
    g = nx.DiGraph()
    for j in range(2):
        g.add_edges_from([('s', j), (j, 'u')])
    for i in range(k):
        g.add_edge('u', ('v',i))
        if i:
            for h in range(3):
                g.add_edges_from([(('v',i),(i,h)), ((i,h),('v',i-1))])
    sink = ('v',0)
    copies = g.number_of_edges()+1
    assert nx.edge_connectivity(g, 's', sink) == 2
    order = list(nx.topological_sort(g))
    for i in reversed(range(k)):
        a, b = Counter(s=1), Counter({sink:1})
        for v in order:
            for w in g[v]:
                a[w] += a[v]
        for w in reversed(order):
            for v in g.pred[w]:
                b[v] += b[w]
        load = {(x,y): a[x]*b[y]*copies for x,y in g.edges}
        best = max(load.values())
        assert best > a[sink]  # every private edge
        winners = {e for e in load if load[e] == best}
        assert winners == {('u', ('v',i))}
        g.remove_edge('u', ('v',i))
    assert not nx.has_path(g, 's', sink)
    assert len(g)+copies == 11*k
    print(f'k={k}, vertices with copies={len(g)+copies}, OPT=2, greedy={k}')


if __name__ == '__main__':
    possible = list(combinations(range(4), 2))
    cases = cycles = 0
    for size in range(7):
        for arcs in combinations(possible, size):
            for pairs in [[(0,3)], [(0,2),(1,3)], [(0,3),(1,2)]]:
                cycles += check(arcs, pairs)
                cases += 1
    print(f'{cases} DAG/demand cases, {cycles} broken cycles, all comparisons passed')
    for k in (2, 4, 8, 16, 32, 64, 128, 256):
        greedy(k)
