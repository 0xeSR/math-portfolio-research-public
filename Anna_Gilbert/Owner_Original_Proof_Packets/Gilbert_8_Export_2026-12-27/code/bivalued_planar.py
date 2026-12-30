"""Check of the reduction  planar Vertex Cover (max degree 3)  ->  bi-valued planar Metric Repair.

Weights: light = 2, heavy = 2L+1, with L >= 6.  A cycle is broken iff it has exactly one heavy
edge and at most L light edges.

For an input planar graph H (max degree 3) we build the graph G of the reduction, check that it is
planar, enumerate all broken cycles exactly, classify them, and solve Metric Repair (MR: hit every
broken cycle) and Increase-Only Metric Repair (IOMR: hit every broken cycle in a light edge)
exactly with CP-SAT.  The claimed value of both optima is |E(H)| + VC(H).
"""
import itertools, random, sys
import networkx as nx
from ortools.sat.python import cp_model


class Builder:
    def __init__(self, L):
        self.L = L
        self.G = nx.Graph()
        self.heavy = {}          # edge (frozenset) -> bool
        self.role = {}           # edge -> description
        self.n = 0

    def v(self, name):
        self.G.add_node(name)
        return name

    def e(self, x, y, heavy, role):
        assert x != y and not self.G.has_edge(x, y), (x, y, role)
        self.G.add_edge(x, y)
        k = frozenset((x, y))
        self.heavy[k] = heavy
        self.role[k] = role
        return k

    def path(self, x, y, k, heavy_index, role, tag):
        """Path x -> y with k edges; edge number heavy_index (0-based) is heavy (None: all light)."""
        nodes = [x] + [self.v((tag, i)) for i in range(1, k)] + [y]
        for i in range(k):
            self.e(nodes[i], nodes[i + 1], i == heavy_index, role)
        return nodes


def build(H, L, emb):
    """emb: networkx PlanarEmbedding of H.  Returns builder plus bookkeeping."""
    B = Builder(L)
    eu = {}        # vertex -> its selection edge e_u
    port = {}      # (u, v) -> (tail, head) of the port of u facing v, in ccw orientation
    for u in H.nodes:
        nbrs = list(emb.neighbors_cw_order(u))[::-1] if H.degree(u) else []   # ccw order
        d = len(nbrs)
        if d == 0:
            continue
        a, b = B.v((u, 'a')), B.v((u, 'b'))
        eu[u] = B.e(a, b, False, ('e', u))
        if d == 3:
            c, dd, x1 = B.v((u, 'c')), B.v((u, 'd')), B.v((u, 'x1'))
            # outer cycle ccw: a -> b -> c -> d -> x1 -> a
            B.e(b, c, False, ('port', u, nbrs[0])); port[(u, nbrs[0])] = (b, c)
            B.e(c, dd, False, ('port', u, nbrs[1])); port[(u, nbrs[1])] = (c, dd)
            B.e(dd, x1, True, ('int', u))
            B.e(x1, a, False, ('port', u, nbrs[2])); port[(u, nbrs[2])] = (x1, a)
            l1, l2, l3 = 2, L - 4, 3
            B.path(b, c, l1, None, ('int', u), (u, 'bc'))
            B.path(c, dd, l2, None, ('int', u), (u, 'cd'))
            B.path(dd, a, l3, 1, ('int', u), (u, 'da'))
        elif d == 2:
            y1, y2 = B.v((u, 'y1')), B.v((u, 'y2'))
            # outer cycle ccw: b -> y1 -> a -> y2 -> b  (e_u = ab is a chord)
            B.e(b, y1, False, ('port', u, nbrs[0])); port[(u, nbrs[0])] = (b, y1)
            B.e(y1, a, True, ('int', u))
            B.e(a, y2, True, ('int', u))
            B.e(y2, b, False, ('port', u, nbrs[1])); port[(u, nbrs[1])] = (y2, b)
        elif d == 1:
            y = B.v((u, 'y'))
            # outer cycle ccw: a -> b -> y -> a
            B.e(b, y, False, ('port', u, nbrs[0])); port[(u, nbrs[0])] = (b, y)
            B.e(y, a, True, ('int', u))
        else:
            raise ValueError('max degree 3')
    for (u, v) in H.edges:
        tu, hu = port[(u, v)]
        tv, hv = port[(v, u)]
        # facing ports: head of one meets tail of the other
        B.path(hu, tv, L - 2, None, ('conn', u, v), ('D', u, v, 'light'))
        B.e(hv, tu, True, ('conn', u, v))
    return B, eu, port


def broken_cycles(B):
    L = B.L
    light = nx.Graph()
    light.add_nodes_from(B.G.nodes)
    light.add_edges_from(tuple(k) for k, h in B.heavy.items() if not h)
    cycles = set()
    for k, h in B.heavy.items():
        if not h:
            continue
        x, y = tuple(k)
        # all simple light paths x -> y with <= L edges
        stack = [(x, [x])]
        while stack:
            node, p = stack.pop()
            if node == y:
                es = [frozenset((p[i], p[i + 1])) for i in range(len(p) - 1)]
                cycles.add(frozenset(es + [k]))
                continue
            if len(p) - 1 >= L:
                continue
            for w in light.neighbors(node):
                if w not in p:
                    stack.append((w, p + [w]))
    return cycles


def min_hitting(cycles, allowed):
    m = cp_model.CpModel()
    elems = sorted({e for c in cycles for e in c if allowed(e)}, key=str)
    x = {e: m.NewBoolVar(str(i)) for i, e in enumerate(elems)}
    for c in cycles:
        m.AddBoolOr([x[e] for e in c if allowed(e)])
    m.Minimize(sum(x.values()))
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = 600
    s.parameters.num_workers = 8
    r = s.Solve(m)
    assert r == cp_model.OPTIMAL, s.StatusName(r)
    return round(s.ObjectiveValue())


def vertex_cover(H):
    m = cp_model.CpModel()
    x = {u: m.NewBoolVar(str(u)) for u in H.nodes}
    for u, v in H.edges:
        m.AddBoolOr([x[u], x[v]])
    m.Minimize(sum(x.values()))
    s = cp_model.CpSolver()
    assert s.Solve(m) == cp_model.OPTIMAL
    return round(s.ObjectiveValue())


def classify(B, cycles, eu):
    """Each broken cycle must be (i) inside one gadget, containing e_u and >= 1 port of u, or
    (ii) exactly a D-cycle: the two ports of an H-edge plus its connectors."""
    bad = []
    for c in cycles:
        roles = [B.role[e] for e in c]
        gadgets = {r[1] for r in roles if r[0] in ('e', 'int', 'port')}
        conns = {(r[1], r[2]) for r in roles if r[0] == 'conn'}
        if not conns:
            ok = (len(gadgets) == 1 and any(r[0] == 'e' for r in roles)
                  and any(r[0] == 'port' for r in roles))
        else:
            ok = (len(conns) == 1 and all(r[0] in ('conn', 'port') for r in roles)
                  and sum(r[0] == 'port' for r in roles) == 2)
        if not ok:
            bad.append(roles)
    return bad


def run(H, L, name):
    ok, emb = nx.check_planarity(H)
    assert ok
    B, eu, port = build(H, L, emb)
    planar, _ = nx.check_planarity(B.G)
    cyc = broken_cycles(B)
    bad = classify(B, cyc, eu)
    mr = min_hitting(cyc, lambda e: True)
    iomr = min_hitting(cyc, lambda e: not B.heavy[e])
    vc = vertex_cover(H)
    target = H.number_of_edges() + vc
    degs = sorted(set(dict(B.G.degree).values()))
    print(f"{name:28s} L={L:2d} |V(H)|={H.number_of_nodes():3d} |E(H)|={H.number_of_edges():3d} "
          f"VC={vc:3d} | |V(G)|={B.G.number_of_nodes():4d} planar={planar} maxdeg={max(degs)} "
          f"broken={len(cyc):5d} unexpected={len(bad)} | MR={mr} IOMR={iomr} target={target} "
          f"{'OK' if (planar and not bad and mr == iomr == target) else 'FAIL'}")
    return planar and not bad and mr == iomr == target


def random_planar_maxdeg3(n, seed):
    rng = random.Random(seed)
    k = int(n ** 0.5) + 2
    T = nx.triangular_lattice_graph(k, k)
    T = nx.convert_node_labels_to_integers(T)
    nodes = rng.sample(list(T.nodes), min(n, T.number_of_nodes()))
    S = T.subgraph(nodes).copy()
    edges = list(S.edges)
    rng.shuffle(edges)
    H = nx.Graph()
    H.add_nodes_from(S.nodes)
    for u, v in edges:
        if H.degree(u) < 3 and H.degree(v) < 3 and rng.random() < 0.85:
            H.add_edge(u, v)
    return H


if __name__ == '__main__':
    tests = [
        ('K4', nx.complete_graph(4)),
        ('triangular prism', nx.circular_ladder_graph(3)),
        ('cube', nx.hypercube_graph(3)),
        ('pentagonal prism', nx.circular_ladder_graph(5)),
        ('dodecahedron', nx.dodecahedral_graph()),
        ('path P5 + K1', nx.disjoint_union(nx.path_graph(5), nx.empty_graph(1))),
        ('cycle C7', nx.cycle_graph(7)),
        ('star K1,3', nx.star_graph(3)),
    ]
    for s in range(12):
        tests.append((f'random planar #{s}', random_planar_maxdeg3(14 + 2 * s, s)))
    allok = True
    for L in (6, 7, 9):
        for name, H in tests:
            H = nx.convert_node_labels_to_integers(H)
            allok &= run(H, L, name)
    print('ALL OK' if allok else 'SOME FAILURE')
