"""Average four-point delta on expander families (evidence for Theorem 3): random regular graphs and
Li-Tucci-type graphs (lt_slim.build).  Exact BFS distances, uniform random quadruples."""
import random, sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx, numpy as np
from lt_slim import build, bfs
def avg_fp(G, q, seed):
    rng = random.Random(seed); n = G.number_of_nodes(); adj = [list(G[v]) for v in range(n)]
    vals = []
    for _ in range(q):
        p = [rng.randrange(n) for _ in range(4)]
        D = [bfs(adj, [p[i]], n) for i in range(3)]
        d = lambda i, j: D[min(i, j)][p[max(i, j)]] if min(i, j) < 3 else 0
        S = sorted([d(0,1)+d(2,3), d(0,2)+d(1,3), d(0,3)+d(1,2)], reverse=True)
        vals.append((S[0] - S[1]) / 2)
    return float(np.mean(vals)), float(np.std(vals) / math.sqrt(q))
for n in (1000, 10000, 100000):
    G = nx.random_regular_graph(3, n, seed=1)
    print(f"RRG d=3 n={n:7d}: E delta_fp = {avg_fp(G, 400, 2)}"); sys.stdout.flush()
for h in (7, 10, 13):
    G = build(h, 4, h)
    print(f"Li-Tucci c=4 h={h:2d} n={G.number_of_nodes():7d}: E delta_fp = {avg_fp(G, 400, 3)}"); sys.stdout.flush()
