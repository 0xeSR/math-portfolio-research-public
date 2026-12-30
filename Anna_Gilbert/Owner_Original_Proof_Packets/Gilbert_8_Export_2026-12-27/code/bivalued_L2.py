"""Ratio in (2,3] (L = 2: broken cycles = triangles with one heavy edge).
Vertex gadgets with g(P) = c0 + [P != all]; H-edges realized by a strip of three triangles
  (t_u,h_u,c): port_u, h_u c (light), t_u c (heavy)
  (h_u,c,t_v): h_u c, c t_v (light), h_u t_v (heavy)
  (c,t_v,h_v): c t_v, port_v, c h_v (heavy)
which hits like a chain with two inner elements: cost 1 + [no port of uv chosen].
Claimed optimum: sum_u c0(deg u) + 2|E(H)| + VC(H).
"""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
import portface
from bivalued_planar import min_hitting, vertex_cover, random_planar_maxdeg3
from bivalued_planar_v2 import TRI, THETA, subdivide_twice
from gadget_g import check as gcheck

G3_L2_MR = ([(0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (3, 5), (3, 6), (4, 6), (5, 6)],
            [(0, 6), (1, 2), (1, 3), (1, 6), (3, 6)], None, [(2, 5), (2, 4), (0, 5)])


def build(H, gad, mirror, flip):
    ok, emb = nx.check_planarity(H); assert ok
    G = nx.Graph(); heavy = {}; role = {}
    def e(x, y, h, r):
        assert x != y and not G.has_edge(x, y), (x, y, r)
        G.add_edge(x, y); k = frozenset((x, y)); heavy[k] = h; role[k] = r
    port = {}
    for u in H.nodes:
        d = H.degree(u)
        if d == 0: continue
        E, Hv, eu, ports = gad[d]
        Hs = {frozenset(x) for x in Hv}; Ps = {frozenset(x) for x in ports}
        for (x, y) in E:
            k = frozenset((x, y))
            e((u, x), (u, y), k in Hs, ('port', u) if k in Ps else ('int', u))
        o = portface.port_face_order(gad[d])
        if mirror[d]:
            o = [(h, t) for (t, h) in reversed(o)]
        nb = list(emb.neighbors_cw_order(u))
        if not flip: nb = nb[::-1]
        for (t, h), v in zip(o, nb):
            port[(u, v)] = ((u, t), (u, h))
    for (u, v) in H.edges:
        tu, hu = port[(u, v)]; tv, hv = port[(v, u)]
        c = ('c', u, v)
        e(hu, c, False, ('strip', u, v)); e(tu, c, True, ('strip', u, v))
        e(c, tv, False, ('strip', u, v)); e(hu, tv, True, ('strip', u, v))
        e(c, hv, True, ('strip', u, v))
    return G, heavy, role


def triangles(G, heavy):
    out = []
    for a, b, c in (t for t in nx.enumerate_all_cliques(G) if len(t) == 3):
        es = [frozenset((a, b)), frozenset((b, c)), frozenset((a, c))]
        if sum(heavy[x] for x in es) == 1:
            out.append(frozenset(es))
    return out


def run(H, gad, c0, mode, name):
    for combo in itertools.product([False, True], repeat=3):
        mirror = dict(zip((1, 2, 3), combo))
        for flip in (False, True):
            G, heavy, role = build(H, gad, mirror, flip)
            if nx.check_planarity(G)[0]:
                break
        else:
            continue
        break
    else:
        print(name, 'NO PLANAR ASSEMBLY'); return False
    cyc = triangles(G, heavy)
    io = mode == 'IOMR'
    opt = min_hitting(cyc, (lambda x: not heavy[x]) if io else (lambda x: True))
    tgt = sum(c0[H.degree(u)] for u in H.nodes if H.degree(u) > 0) + 2 * H.number_of_edges() + vertex_cover(H)
    res = opt == tgt
    print(f"{mode} {name:18s} planar=True maxdeg={max(d for _, d in G.degree())} broken={len(cyc)} opt={opt} target={tgt} {'OK' if res else 'FAIL'}")
    sys.stdout.flush()
    return res


if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'MR'
    g3 = G3_L2_MR
    io = mode == 'IOMR'
    c03 = gcheck(nx.Graph(g3[0]), {frozenset(h) for h in g3[1]}, [frozenset(p) for p in g3[3]], 2, io)
    print('gadget cost condition holds:', bool(c03), c03[0] if c03 else None)
    tri_c = gcheck(nx.Graph(TRI[0]), {frozenset(h) for h in TRI[1]}, [frozenset(p) for p in TRI[3]], 2, io)
    th_c = gcheck(nx.Graph(THETA[0]), {frozenset(h) for h in THETA[1]}, [frozenset(p) for p in THETA[3]], 2, io)
    print('triangle gadget:', tri_c and tri_c[0], ' theta gadget:', th_c and th_c[0])
    c0 = {1: tri_c[0], 2: th_c[0], 3: c03[0]}
    gad = {1: TRI, 2: THETA, 3: g3}
    base = [('K4', nx.complete_graph(4)), ('prism', nx.circular_ladder_graph(3)), ('cube', nx.hypercube_graph(3)),
            ('dodecahedron', nx.dodecahedral_graph()), ('star', nx.star_graph(3)), ('C7', nx.cycle_graph(7))]
    for s in range(5):
        base.append((f'rand{s}', random_planar_maxdeg3(12 + 3 * s, 300 + s)))
    ok = True
    for name, H0 in base:
        for sub in (False, True):
            H = nx.convert_node_labels_to_integers(subdivide_twice(H0) if sub else H0)
            ok &= run(H, gad, c0, mode, name + (' sub2' if sub else ''))
    print(mode, 'ALL OK' if ok else 'SOME FAILURE')
