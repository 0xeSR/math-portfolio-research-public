"""Planarity-robust assembly check for the L=3 gadgets (MR gadget G3_L3_MR, IOMR gadget G3_L3).
Each gadget type may be mirrored independently; we accept the first planar combination."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
import bivalued_planar_v2 as v2, portface
from bivalued_planar import broken_cycles, min_hitting, vertex_cover, random_planar_maxdeg3
from bivalued_planar_v2 import TRI, THETA, subdivide_twice, B
from bivalued_v3 import G3_L3, gadget_cost
G3_L3_MR = ([(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (1, 4), (2, 3), (2, 4), (2, 5), (4, 5), (4, 6)],
            [(0, 1), (0, 2), (1, 4)], (0, 6), [(2, 4), (0, 4), (2, 3)])

MIRROR = {}
def order(spec):
    o = portface.port_face_order(spec)
    if MIRROR.get(id(spec)):
        o = [(h, t) for (t, h) in reversed(o)]
    return o
v2.port_face_order = order

def assemble(H, L, gad):
    for combo in itertools.product([False, True], repeat=3):
        for d, s in zip((1, 2, 3), combo):
            MIRROR[id(gad[d])] = s
        for flip in (False, True):
            G, heavy, role = v2.build(H, L, gad, flip)
            if nx.check_planarity(G)[0]:
                return G, heavy, role
    return None

def run(mode, g3):
    L = 3; io = mode == 'IOMR'
    c0 = {1: 0, 2: 0, 3: gadget_cost(g3, L, io)}
    gad = {1: TRI, 2: THETA, 3: g3}
    base = [('K4', nx.complete_graph(4)), ('prism', nx.circular_ladder_graph(3)), ('cube', nx.hypercube_graph(3)),
            ('dodecahedron', nx.dodecahedral_graph()), ('star', nx.star_graph(3))]
    for s in range(4):
        base.append((f'rand{s}', random_planar_maxdeg3(12 + 3 * s, 200 + s)))
    ok = True
    for name, H0 in base:
        H = nx.convert_node_labels_to_integers(subdivide_twice(H0))
        r = assemble(H, L, gad)
        if r is None:
            print(name, 'NO PLANAR ASSEMBLY'); ok = False; continue
        G, heavy, role = r
        b = B(); b.G = G; b.heavy = heavy; b.L = L
        cyc = broken_cycles(b)
        bad = 0
        for c in cyc:
            rs = [role[x] for x in c]
            conns = {q[1:] for q in rs if q[0] == 'conn'}
            if conns:
                good = len(conns) == 1 and all(q[0] in ('conn', 'port') for q in rs) and sum(q[0] == 'port' for q in rs) == 2
            else:
                good = len({q[1] for q in rs}) == 1
            bad += not good
        opt = min_hitting(cyc, (lambda x: not heavy[x]) if io else (lambda x: True))
        tgt = sum(c0[H.degree(u)] for u in H.nodes if H.degree(u) > 0) + H.number_of_edges() + vertex_cover(H)
        res = (not bad) and opt == tgt
        ok &= res
        print(f"{mode} {name+' sub2':20s} planar=True maxdeg={max(d for _, d in G.degree())} broken={len(cyc)} "
              f"unexpected={bad} opt={opt} target={tgt} {'OK' if res else 'FAIL'}"); sys.stdout.flush()
    print(mode, 'ALL OK' if ok else 'SOME FAILURE')

run('MR', G3_L3_MR)
run('IOMR', G3_L3)
