"""Dynamic program for (IO-)Metric Repair on two-terminal series-parallel graphs, profile (cost, d, r).

For a component K with terminals u, v and a choice S of modified edges inside K:
  d = dist_{K-S}(u, v)                         (inf if disconnected)
  r = max over edges e=xy of K that still need it of  w(e) - a_e,
      a_e = min(dist(x,u)+dist(v,y), dist(x,v)+dist(u,y)) in K-e-S,
  i.e. the outside u-v distance must be >= r.  Internal constraints are checked on the way up.
Leaf edge of weight w: keep (0, w, w); modify (1, inf, w) for IOMR, (1, inf, -inf) for MR.
Series:   (c1+c2, d1+d2, max(r1-d2, r2-d1)).
Parallel: (c1+c2, min(d1,d2), max(r1,r2)), feasible iff d2 >= r1 and d1 >= r2.
Root: no outside, so the answer is the least c with a feasible profile.
For each cost only Pareto-optimal (d max, r min) pairs are kept; we record the largest frontier.
The DP is checked against an exact CP-SAT solver with a shortest-path separation oracle.
"""
import random, sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx

INF = float('inf')


class Node:
    def __init__(self, kind, kids=(), w=None, edge=None):
        self.kind, self.kids, self.w, self.edge = kind, list(kids), w, edge


def pareto(points):
    """points: list of (d, r); keep those not dominated (d larger and r smaller is better)."""
    pts = sorted(set(points), key=lambda p: (-p[0], p[1]))
    out, best_r = [], INF
    for d, r in pts:
        if r < best_r:
            out.append((d, r)); best_r = r
    return out


def combine(F1, F2, op, budget):
    F = {}
    for c1, P1 in F1.items():
        for c2, P2 in F2.items():
            c = c1 + c2
            if c > budget:
                continue
            acc = F.setdefault(c, [])
            for d1, r1 in P1:
                for d2, r2 in P2:
                    if op == 'S':
                        acc.append((d1 + d2, max(r1 - d2, r2 - d1)))
                    else:
                        if d2 >= r1 and d1 >= r2:
                            acc.append((min(d1, d2), max(r1, r2)))
    G = {}
    for c in sorted(F):
        P = pareto(F[c])
        # also dominated by cheaper profiles
        prev = [p for cc in G for p in G[cc]]
        P = [p for p in P if not any(q[0] >= p[0] and q[1] <= p[1] for q in prev)]
        if P:
            G[c] = P
    return G


def solve(node, mode, budget, stats):
    if node.kind == 'E':
        w = node.w
        F = {0: [(w, w)], 1: [(INF, w if mode == 'IOMR' else -INF)]}
        return F
    Fs = [solve(k, mode, budget, stats) for k in node.kids]
    F = Fs[0]
    for G2 in Fs[1:]:
        F = combine(F, G2, node.kind, budget)
    stats['max_frontier'] = max(stats['max_frontier'], max((len(v) for v in F.values()), default=0))
    stats['max_total'] = max(stats['max_total'], sum(len(v) for v in F.values()))
    return F


def random_sp(m_target, rng, wmax):
    """Random two-terminal SP graph as a decomposition tree; returns (tree, graph, terminals)."""
    counter = [0]
    def newv():
        counter[0] += 1; return counter[0]
    def build(u, v, m):
        if m == 1:
            return Node('E', w=rng.randint(1, wmax), edge=(u, v))
        if rng.random() < 0.5 and m >= 2:
            k = rng.randint(1, m - 1); mid = newv()
            return Node('S', [build(u, mid, k), build(mid, v, m - k)])
        k = rng.randint(1, m - 1)
        # parallel: avoid two single edges between the same pair (keep the graph simple)
        a = k if k >= 2 else 2
        b = m - k if m - k >= 2 else 2
        if rng.random() < 0.3:
            return Node('P', [Node('E', w=rng.randint(1, wmax), edge=(u, v)), build(u, v, max(2, m - 1))])
        return Node('P', [build(u, v, a), build(u, v, b)])
    s, t = newv(), newv()
    tree = build(s, t, m_target)
    G = nx.Graph(); W = {}
    def collect(nd):
        if nd.kind == 'E':
            u, v = nd.edge
            assert not G.has_edge(u, v)
            G.add_edge(u, v); W[frozenset((u, v))] = nd.w
        for k in nd.kids:
            collect(k)
    try:
        collect(tree)
    except AssertionError:
        return None
    return tree, G, W


def check(trials, m, wmax, seed):
    from tw3_partition import optimum
    rng = random.Random(seed); bad = 0; done = 0; worst = 0
    while done < trials:
        r = random_sp(m, rng, wmax)
        if r is None:
            continue
        tree, G, W = r
        done += 1
        for mode in ('IOMR', 'MR'):
            st = {'max_frontier': 0, 'max_total': 0}
            F = solve(tree, mode, G.number_of_edges(), st)
            dp = min(F) if F else None
            ex = optimum(G, W, mode == 'IOMR', G.number_of_edges())
            worst = max(worst, st['max_frontier'])
            if dp != ex:
                bad += 1
                print('MISMATCH', mode, dp, ex, sorted((tuple(sorted(k)), w) for k, w in W.items()))
    print(f"check m={m} wmax={wmax}: {trials} graphs x 2 modes, mismatches={bad}, largest frontier per cost={worst}")
    sys.stdout.flush()


def growth(seed):
    rng = random.Random(seed)
    for m in (20, 40, 80, 160, 320):
        mf = mt = 0
        for _ in range(5):
            r = None
            while r is None:
                r = random_sp(m, rng, 2 ** 40)
            tree, G, W = r
            st = {'max_frontier': 0, 'max_total': 0}
            solve(tree, 'IOMR', G.number_of_edges(), st)
            mf = max(mf, st['max_frontier']); mt = max(mt, st['max_total'])
        print(f"growth m={m:4d}: largest Pareto frontier for one cost = {mf}, largest total over costs = {mt}")
        sys.stdout.flush()


if __name__ == '__main__':
    check(60, 9, 20, 1)
    check(60, 14, 50, 2)
    check(30, 18, 1000, 3)
    growth(4)
