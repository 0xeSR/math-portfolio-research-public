"""Average slimness of geodesic triangles in Li-Tucci-type expanders (arXiv:1303.2952, Sec. 5).
Graph: complete binary tree of depth h (2^h leaves); a random 3-regular graph A on 2^h vertices;
a uniformly random bijection leaves <-> V(A); every A-edge and every matching edge is replaced by
a path of length c.  Maximum degree 4.  Evidence only: Monte Carlo over random triangles.
"""
import random, sys, math
from collections import deque
import networkx as nx
import numpy as np


def build(h, c, seed):
    rng = random.Random(seed)
    G = nx.Graph()
    nleaf = 2 ** h
    # tree nodes 1..2^{h+1}-1, leaves 2^h..2^{h+1}-1
    for v in range(2, 2 ** (h + 1)):
        G.add_edge(('T', v), ('T', v // 2))
    A = nx.random_regular_graph(3, nleaf, seed=seed)
    perm = list(range(nleaf)); rng.shuffle(perm)
    def path(a, b, tag):
        prev = a
        for i in range(1, c):
            node = (tag, i); G.add_edge(prev, node); prev = node
        G.add_edge(prev, b)
    for i in range(nleaf):
        path(('T', nleaf + i), ('A', perm[i]), ('M', i))
    for (a, b) in A.edges:
        path(('A', a), ('A', b), ('E', a, b))
    return nx.convert_node_labels_to_integers(G)


def bfs(adj, srcs, n):
    dist = [-1] * n; dq = deque()
    for s in srcs:
        dist[s] = 0; dq.append(s)
    while dq:
        x = dq.popleft()
        for y in adj[x]:
            if dist[y] < 0:
                dist[y] = dist[x] + 1; dq.append(y)
    return dist


def geod(adj, da, b, rng):
    p = [b]; x = b
    while da[x] > 0:
        x = rng.choice([y for y in adj[x] if da[y] == da[x] - 1]); p.append(x)
    return p


def avg_slim(G, trials, seed):
    rng = random.Random(seed); n = G.number_of_nodes()
    adj = [list(G[v]) for v in range(n)]
    sl = []
    for _ in range(trials):
        x, y, z = (rng.randrange(n) for _ in range(3))
        dx, dy = bfs(adj, [x], n), bfs(adj, [y], n)
        Sxy, Sxz, Syz = geod(adj, dx, y, rng), geod(adj, dx, z, rng), geod(adj, dy, z, rng)
        s = 0
        for side, others in ((Sxy, Sxz + Syz), (Sxz, Sxy + Syz), (Syz, Sxy + Sxz)):
            d = bfs(adj, others, n); s = max(s, max(d[v] for v in side))
        sl.append(s)
    return float(np.mean(sl)), float(np.std(sl) / math.sqrt(len(sl)))


if __name__ == '__main__':
    for c in (4, 8):
        for h in (7, 9, 11, 13):
            G = build(h, c, h)
            m, se = avg_slim(G, 120, 1)
            print(f"c={c} h={h:2d} n={G.number_of_nodes():7d}  mean slimness={m:6.2f} +- {se:4.2f}  (log2 n = {math.log2(G.number_of_nodes()):5.2f})")
            sys.stdout.flush()
