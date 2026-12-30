"""Search for a degree-3 vertex gadget for bi-valued planar metric repair with small L.

A gadget is a planar graph U with a light edge e_u and three light port edges on one common face,
and a heavy/light labelling, such that (cycles with exactly one heavy edge and <= L light edges are
broken):
  (R1) every broken cycle of U contains e_u and at least one port;
  (R2) for every port p there is a broken cycle containing e_u and p and no other port.
Searched over all graphs with <= 7 vertices (networkx atlas) and random planar graphs on 8-9
vertices; the labelling is found by CP-SAT for each choice of (graph, face, e_u, ports).
"""
import itertools, random, sys
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from ortools.sat.python import cp_model


def short_cycles(G, maxlen):
    """All simple cycles with <= maxlen edges, as frozensets of edges (frozensets)."""
    out = set()
    nodes = sorted(G.nodes)
    idx = {v: i for i, v in enumerate(nodes)}
    for s in nodes:
        stack = [(s, [s])]
        while stack:
            v, p = stack.pop()
            for w in G.neighbors(v):
                if w == s and len(p) >= 3:
                    es = frozenset(frozenset((p[i], p[(i + 1) % len(p)])) for i in range(len(p)))
                    out.add(es)
                elif w not in p and idx[w] > idx[s] and len(p) < maxlen:
                    stack.append((w, p + [w]))
    return list(out)


def faces(emb):
    seen, fs = set(), []
    for u, v in emb.edges():
        if (u, v) in seen:
            continue
        f = emb.traverse_face(u, v, mark_half_edges=seen)
        fs.append(f)
    return fs


def solve(edges, cycles, eu, ports, L):
    m = cp_model.CpModel()
    h = {e: m.NewBoolVar('') for e in edges}
    for e in [eu] + list(ports):
        m.Add(h[e] == 0)
    good = {p: [] for p in ports}
    for C in cycles:
        s = sum(h[e] for e in C)
        # cycles with more than L+1 edges are never broken
        if len(C) > L + 1:
            continue
        okR1 = (eu in C) and any(p in C for p in ports)
        if not okR1:
            m.Add(s != 1)
        else:
            inside = [p for p in ports if p in C]
            if len(inside) == 1:
                b = m.NewBoolVar('')
                m.Add(s == 1).OnlyEnforceIf(b)
                good[inside[0]].append(b)
    for p in ports:
        if not good[p]:
            return None
        m.AddBoolOr(good[p])
    sv = cp_model.CpSolver()
    sv.parameters.num_workers = 1
    r = sv.Solve(m)
    if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return [e for e in edges if sv.Value(h[e])]
    return None


def try_graph(G, L, report):
    if G.number_of_edges() < 4 or not nx.is_connected(G):
        return False
    ok, emb = nx.check_planarity(G)
    if not ok:
        return False
    edges = [frozenset(e) for e in G.edges]
    cycles = short_cycles(G, L + 1)
    for f in faces(emb):
        fe = list({frozenset((f[i], f[(i + 1) % len(f)])) for i in range(len(f))})
        if len(fe) < 3:
            continue
        for ports in itertools.combinations(fe, 3):
            for eu in edges:
                if eu in ports:
                    continue
                sol = solve(edges, cycles, eu, ports, L)
                if sol is not None:
                    report(G, eu, ports, sol, f)
                    return True
    return False


def random_planar(n, rng):
    while True:
        G = nx.Graph()
        G.add_nodes_from(range(n))
        es = list(itertools.combinations(range(n), 2))
        rng.shuffle(es)
        for u, v in es:
            G.add_edge(u, v)
            if not nx.check_planarity(G)[0]:
                G.remove_edge(u, v)
        # thin out
        for e in list(G.edges):
            if rng.random() < rng.choice([0.2, 0.35, 0.5]):
                G.remove_edge(*e)
        if nx.is_connected(G):
            return G


if __name__ == '__main__':
    Ls = [int(x) for x in sys.argv[1:]] or [5, 4, 3, 2]
    for L in Ls:
        found = []

        def report(G, eu, ports, heavy, face):
            found.append((sorted(G.edges), sorted(tuple(sorted(eu))), [tuple(sorted(p)) for p in ports],
                          sorted(tuple(sorted(e)) for e in heavy)))
        n_tried = 0
        for G in graph_atlas_g()[1:]:
            if G.number_of_nodes() < 3:
                continue
            n_tried += 1
            if try_graph(G, L, report):
                break
        if not found:
            rng = random.Random(L)
            for t in range(3000):
                G = random_planar(rng.choice([8, 9]), rng)
                n_tried += 1
                if try_graph(G, L, report):
                    break
        print(f"L={L}: tried {n_tried} graphs; found={bool(found)}")
        for f in found:
            print("  edges:", f[0]);
            print("  e_u:", f[1], " ports:", f[2], " heavy:", f[3])
        sys.stdout.flush()
