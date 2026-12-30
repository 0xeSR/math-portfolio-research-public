"""Check the vertex-cover reduction with gadgets satisfying the weaker cost condition
g(P) = c0 + [P != all ports]  (gadget_g.py).  H is subdivided twice (girth >= 9).
Claimed optimum: sum over vertices of c0(deg) + |E(H)| + VC(H), for MR and IOMR.
Also checks: planarity, and that every broken cycle lies inside one gadget or is a D-cycle.
"""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from bivalued_planar import broken_cycles, min_hitting, vertex_cover, random_planar_maxdeg3
from bivalued_planar_v2 import build, TRI, THETA, subdivide_twice, B
from gadget_g import check as gcheck

G3_L3 = ([(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (1, 2), (1, 4), (1, 5), (1, 7), (2, 7), (4, 5), (4, 6), (4, 7), (6, 7)],
         [(0, 4), (0, 5), (1, 4), (4, 5)], (6, 7), [(1, 2), (0, 2), (0, 1)])   # e_u entry unused here


def gadget_cost(spec, L, io):
    E, Hv, eu, ports = spec
    g = nx.Graph(E)
    r = gcheck(g, {frozenset(h) for h in Hv}, [frozenset(p) for p in ports], L, io)
    return r[0] if r else None


def run(H, L, gad, c0, name):
    for flip in (False, True):
        G, heavy, role = build(H, L, gad, flip)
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
            ok = len(conns) == 1 and all(r[0] in ('conn', 'port') for r in rs) and sum(r[0] == 'port' for r in rs) == 2
        else:
            ok = len({r[1] for r in rs}) == 1
        bad += not ok
    mr = min_hitting(cyc, lambda x: True)
    io = min_hitting(cyc, lambda x: not heavy[x])
    tgt = sum(c0[H.degree(u)] for u in H.nodes if H.degree(u) > 0) + H.number_of_edges() + vertex_cover(H)
    good = (not bad) and mr == io == tgt
    print(f"{name:22s} L={L} |V(G)|={G.number_of_nodes():4d} broken={len(cyc):4d} unexpected={bad} "
          f"MR={mr} IOMR={io} target={tgt} {'OK' if good else 'FAIL'}"); sys.stdout.flush()
    return good


if __name__ == '__main__':
    L = 3
    for io in (True, False):
        print('gadget c0 (', 'IOMR' if io else 'MR', ') =', gadget_cost(G3_L3, L, io))
    gad = {1: TRI, 2: THETA, 3: G3_L3}
    c0 = {1: 0, 2: 0, 3: gadget_cost(G3_L3, L, True)}
    base = [('K4', nx.complete_graph(4)), ('prism', nx.circular_ladder_graph(3)), ('cube', nx.hypercube_graph(3)),
            ('dodecahedron', nx.dodecahedral_graph()), ('star', nx.star_graph(3))]
    for s in range(4):
        base.append((f'rand{s}', random_planar_maxdeg3(12 + 3 * s, 200 + s)))
    allok = True
    for name, H0 in base:
        H = nx.convert_node_labels_to_integers(subdivide_twice(H0))
        allok &= run(H, L, gad, c0, name + ' sub2')
    print('ALL OK' if allok else 'SOME FAILURE')
