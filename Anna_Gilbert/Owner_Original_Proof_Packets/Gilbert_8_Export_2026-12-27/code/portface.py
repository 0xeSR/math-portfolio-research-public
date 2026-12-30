"""Gadget embedding in which the ports share a face: embed the graph with each port subdivided (t_i)
and a vertex X joined to all t_i, then read off the rotation system of the gadget itself.  The port
order is then found by the same face walk as in bivalued_planar_v2.port_face_order."""
import networkx as nx

def port_face_order(spec):
    E, Hv, eu, ports = spec
    R = nx.Graph(E); tv = {}
    for i, (a, b) in enumerate(ports):
        R.remove_edge(a, b); t = ('t', i); R.add_edge(a, t); R.add_edge(t, b); R.add_edge(t, 'X'); tv[t] = (a, b)
    ok, emb = nx.check_planarity(R)
    assert ok, 'ports never share a face'
    rot = {}
    for v in nx.Graph(E).nodes:
        nb = []
        for w in emb.neighbors_cw_order(v):
            if w in tv:
                a, b = tv[w]; w = b if v == a else a
            nb.append(w)
        rot[v] = nb
    P = nx.PlanarEmbedding(); P.set_data(rot)
    P.check_structure()
    Ps = {frozenset(p) for p in ports}; seen = set()
    for u, v in P.edges():
        if (u, v) in seen: continue
        f = P.traverse_face(u, v, mark_half_edges=seen)
        darts = [(f[i], f[(i + 1) % len(f)]) for i in range(len(f))]
        hit = [d for d in darts if frozenset(d) in Ps]
        if len({frozenset(d) for d in hit}) == len(Ps) and len(hit) == len(Ps):
            return hit
    raise ValueError('no common face found')
