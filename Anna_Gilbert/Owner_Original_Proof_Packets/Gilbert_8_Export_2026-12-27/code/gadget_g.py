"""Search for degree-3 vertex gadgets with the weaker cost condition, for small L.

Gadget: planar graph U, heavy/light labels, three light ports on one face.  Broken cycles: one heavy
edge and <= L light edges.  For P a subset of the ports (already chosen, paid for elsewhere), let
g(P) = least number of NON-port edges hitting every broken cycle of U that misses P
(IOMR: an edge counts only if it is a light edge of the cycle).  Wanted: g(P) = c0 + [P != all ports]
for all 8 subsets P, for some c0.  Then the vertex-cover reduction of Theorem A goes through with
optimum = n*c0 + |E(H)| + VC(H).
"""
import itertools, random, sys
import networkx as nx


def cycles_upto(G, k):
    out = set()
    nodes = sorted(G.nodes); idx = {v: i for i, v in enumerate(nodes)}
    for s in nodes:
        st = [(s, [s])]
        while st:
            v, p = st.pop()
            for w in G[v]:
                if w == s and len(p) >= 3:
                    out.add(frozenset(frozenset((p[i], p[(i + 1) % len(p)])) for i in range(len(p))))
                elif w not in p and idx[w] > idx[s] and len(p) < k:
                    st.append((w, p + [w]))
    return list(out)


def min_hit(sets, universe):
    """smallest subset of universe meeting every set (sets: list of frozensets)."""
    if not sets:
        return 0
    if any(not (s & universe) for s in sets):
        return None
    for k in range(1, len(universe) + 1):
        for comb in itertools.combinations(sorted(universe, key=str), k):
            cs = set(comb)
            if all(s & cs for s in sets):
                return k
        if k > 6:
            return None
    return None


def check(G, heavy, ports, L, io=True):
    cyc = cycles_upto(G, L + 1)
    broken = []
    for C in cyc:
        h = [e for e in C if e in heavy]
        if len(h) == 1 and len(C) - 1 <= L:
            light = frozenset(e for e in C if e not in heavy) if io else frozenset(C)
            broken.append((C, light))
    if not broken:
        return None
    portset = set(ports)
    nonport = frozenset(e for e in map(frozenset, G.edges) if e not in portset)
    g = {}
    for r in range(4):
        for P in itertools.combinations(ports, r):
            P = set(P)
            need = [light & nonport for C, light in broken if not (C & P)]
            # a cycle missing P must be hit by a non-port light edge
            v = min_hit(need, nonport)
            if v is None:
                return None
            g[frozenset(P)] = v
    c0 = g[frozenset(ports)]
    if all(g[P] == c0 + (P != frozenset(ports)) for P in g):
        return c0, g
    return None


def random_planar(n, rng):
    G = nx.Graph(); G.add_nodes_from(range(n))
    es = list(itertools.combinations(range(n), 2)); rng.shuffle(es)
    for u, v in es:
        G.add_edge(u, v)
        if not nx.check_planarity(G)[0]:
            G.remove_edge(u, v)
    for e in list(G.edges):
        if rng.random() < rng.choice([0.15, 0.3, 0.45]):
            G.remove_edge(*e)
    return G if nx.is_connected(G) else None


def faces(G):
    ok, emb = nx.check_planarity(G)
    seen, fs = set(), []
    for u, v in emb.edges():
        if (u, v) in seen: continue
        fs.append(emb.traverse_face(u, v, mark_half_edges=seen))
    return fs


def search(L, tries, seed):
    rng = random.Random(seed)
    for t in range(tries):
        G = random_planar(rng.randint(5, 9), rng)
        if G is None or G.number_of_edges() < 6: continue
        E = [frozenset(e) for e in G.edges]
        for f in faces(G):
            fe = list({frozenset((f[i], f[(i + 1) % len(f)])) for i in range(len(f))})
            if len(fe) < 3: continue
            for _ in range(30):
                ports = rng.sample(fe, 3)
                rest = [e for e in E if e not in ports]
                heavy = {e for e in rest if rng.random() < rng.choice([0.2, 0.35, 0.5])}
                r = check(G, heavy, ports, L)
                if r:
                    return G, heavy, ports, r
    return None


if __name__ == '__main__':
    for L in [int(a) for a in sys.argv[1:]] or [3, 2]:
        res = search(L, 6000, L)
        if res:
            G, heavy, ports, (c0, g) = res
            print(f"L={L}: FOUND gadget c0={c0}")
            print("  edges", sorted(tuple(sorted(e)) for e in G.edges))
            print("  heavy", sorted(tuple(sorted(e)) for e in heavy))
            print("  ports", [tuple(sorted(p)) for p in ports])
        else:
            print(f"L={L}: none found")
        sys.stdout.flush()
