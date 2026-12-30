"""General checker: planar Vertex Cover (max deg 3) -> bi-valued planar Metric Repair, any gadget set.

A gadget spec: (edges, heavy_edges, e_u, ports).  The ports must lie on one face of the gadget.
D-cycle for an H-edge uv: port of u, light path of L-2 edges, port of v, one heavy edge.
Weights: light 2, heavy 2L+1, so a cycle is broken iff it has exactly one heavy edge and <= L light
edges.  Checks: planarity of the assembled graph, exact list of broken cycles (each must be a
gadget cycle through e_u and a port, or a D-cycle), and MR = IOMR = |E(H)| + VC(H) by CP-SAT.
"""
import random, sys
import networkx as nx
from ortools.sat.python import cp_model
sys.path.insert(0, '.')
from bivalued_planar import broken_cycles, min_hitting, vertex_cover, random_planar_maxdeg3


def U_family(L):
    """Degree-3 gadget for L >= 6 (chord lengths 2, L-4, 3)."""
    E, Hv = [], []
    def add(x, y, h=False):
        E.append((x, y));  Hv.append((x, y)) if h else None
    add('a', 'b'); add('b', 'c'); add('c', 'd'); add('d', 'x1', True); add('x1', 'a')
    def path(x, y, k, hi, tag):
        nodes = [x] + [f'{tag}{i}' for i in range(1, k)] + [y]
        for i in range(k):
            add(nodes[i], nodes[i + 1], i == hi)
    path('b', 'c', 2, None, 'p'); path('c', 'd', L - 4, None, 'q'); path('d', 'a', 3, 1, 'r')
    return E, Hv, ('a', 'b'), [('b', 'c'), ('c', 'd'), ('x1', 'a')]


G5 = ([(0, 1), (0, 2), (0, 5), (0, 6), (1, 2), (1, 4), (1, 5), (2, 3), (2, 6), (3, 4)],
      [(1, 5)], (0, 5), [(0, 1), (0, 2), (1, 2)])
G4 = ([(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (2, 3), (2, 6), (3, 4), (4, 5), (4, 6)],
      [(4, 6)], (2, 6), [(3, 4), (0, 2), (0, 4)])
THETA = ([('a', 'b'), ('b', 'y1'), ('y1', 'a'), ('a', 'y2'), ('y2', 'b')],
         [('y1', 'a'), ('a', 'y2')], ('a', 'b'), [('b', 'y1'), ('y2', 'b')])
TRI = ([('a', 'b'), ('b', 'y'), ('y', 'a')], [('y', 'a')], ('a', 'b'), [('b', 'y')])


def port_face_order(spec):
    """Return the ports in the cyclic order of a face containing all of them, each oriented
    along the traversal, plus the traversal itself."""
    E, Hv, eu, ports = spec
    g = nx.Graph(E)
    ok, emb = nx.check_planarity(g)
    assert ok
    P = {frozenset(p) for p in ports}
    seen = set()
    for u, v in emb.edges():
        if (u, v) in seen:
            continue
        f = emb.traverse_face(u, v, mark_half_edges=seen)
        darts = [(f[i], f[(i + 1) % len(f)]) for i in range(len(f))]
        hit = [d for d in darts if frozenset(d) in P]
        if len({frozenset(d) for d in hit}) == len(P) and len(hit) == len(P):
            return hit
    raise ValueError('ports not on one face')


def build(H, L, gadgets, flip):
    ok, emb = nx.check_planarity(H)
    assert ok
    G = nx.Graph(); heavy = {}; role = {}
    def e(x, y, h, r):
        assert x != y and not G.has_edge(x, y), (x, y, r)
        G.add_edge(x, y); k = frozenset((x, y)); heavy[k] = h; role[k] = r
    port = {}
    for u in H.nodes:
        d = H.degree(u)
        if d == 0:
            continue
        spec = gadgets[d]
        E, Hv, eu, ports = spec
        Hs = {frozenset(x) for x in Hv}; Ps = {frozenset(x) for x in ports}
        for (x, y) in E:
            k = frozenset((x, y))
            r = ('e', u) if k == frozenset(eu) else ('port', u) if k in Ps else ('int', u)
            e((u, x), (u, y), k in Hs, r)
        order = port_face_order(spec)
        nb = list(emb.neighbors_cw_order(u))
        if not flip:
            nb = nb[::-1]
        for (t, h), v in zip(order, nb):
            port[(u, v)] = ((u, t), (u, h))
    for (u, v) in H.edges:
        tu, hu = port[(u, v)]; tv, hv = port[(v, u)]
        nodes = [hu] + [('D', u, v, i) for i in range(1, L - 2)] + [tv]
        for i in range(len(nodes) - 1):
            e(nodes[i], nodes[i + 1], False, ('conn', u, v))
        e(hv, tu, True, ('conn', u, v))
    return G, heavy, role


class B:
    pass


def check(H, L, gadgets, name):
    for flip in (False, True):
        G, heavy, role = build(H, L, gadgets, flip)
        if nx.check_planarity(G)[0]:
            break
    else:
        print(name, 'NOT PLANAR'); return False
    b = B(); b.G = G; b.heavy = heavy; b.L = L
    cyc = broken_cycles(b)
    bad = 0
    for c in cyc:
        rs = [role[x] for x in c]
        conns = {r[1:] for r in rs if r[0] == 'conn'}
        if conns:
            ok = len(conns) == 1 and all(r[0] in ('conn', 'port') for r in rs) and \
                sum(r[0] == 'port' for r in rs) == 2
        else:
            ok = len({r[1] for r in rs}) == 1 and any(r[0] == 'e' for r in rs) and \
                any(r[0] == 'port' for r in rs)
        bad += not ok
    mr = min_hitting(cyc, lambda x: True)
    io = min_hitting(cyc, lambda x: not heavy[x])
    tgt = H.number_of_edges() + vertex_cover(H)
    res = (not bad) and mr == io == tgt
    print(f"{name:26s} L={L} |E(H)|={H.number_of_edges():3d} |V(G)|={G.number_of_nodes():4d} "
          f"broken={len(cyc):4d} unexpected={bad} MR={mr} IOMR={io} target={tgt} {'OK' if res else 'FAIL'}")
    return res


def subdivide_twice(H):
    S = nx.Graph(); S.add_nodes_from(H.nodes)
    for u, v in H.edges:
        a, b = ('s', u, v, 1), ('s', u, v, 2)
        S.add_edges_from([(u, a), (a, b), (b, v)])
    return S


if __name__ == '__main__':
    base = [('K4', nx.complete_graph(4)), ('prism', nx.circular_ladder_graph(3)),
            ('cube', nx.hypercube_graph(3)), ('dodecahedron', nx.dodecahedral_graph()),
            ('C5', nx.cycle_graph(5)), ('star', nx.star_graph(3))]
    for s in range(6):
        base.append((f'rand{s}', random_planar_maxdeg3(12 + 3 * s, 100 + s)))
    allok = True
    for L, g3 in [(4, G4), (5, G5), (6, U_family(6)), (8, U_family(8))]:
        gad = {1: TRI, 2: THETA, 3: g3}
        for name, H in base:
            for sub in (False, True):
                HH = subdivide_twice(H) if sub else H
                HH = nx.convert_node_labels_to_integers(HH)
                allok &= check(HH, L, gad, name + (' sub2' if sub else ''))
    print('ALL OK' if allok else 'SOME FAILURE')
