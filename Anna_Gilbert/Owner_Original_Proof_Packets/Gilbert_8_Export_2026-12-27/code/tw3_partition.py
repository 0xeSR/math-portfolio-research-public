"""Partition -> (IO-)Metric Repair on planar graphs of treewidth <= 3 (weights in binary).

Scaled integer weights (all values below are exact):
  rail edges sigma (2), parallel lambda path (two edges x_i+1), spacers (4), end spacers (T+3);
  rung copies a'_i - r - b'_i (two edges T each);  forcing copies b_i - q (heavy 2T+7), q - a_i (2);
  global copies s - s_j (1), s_j - t_j (heavy W+2), t_j - t (1), with W = base + 2T.
Claim: optimum MR = optimum IOMR = n if the Partition instance is a yes-instance, and > n otherwise.
The optimum is computed exactly: CP-SAT hitting set over a growing family of broken cycles; a
candidate set S is accepted only if, for every edge e = xy, the distance from x to y in
G - S - e is >= w(e) (MR: for e not in S), which is exactly "S hits every broken cycle".
"""
import itertools, random, sys
import networkx as nx
from ortools.sat.python import cp_model


def build(xs, copies=None):
    n = len(xs); T2 = sum(xs); assert T2 % 2 == 0; T = T2 // 2
    copies = copies or n + 1
    G = nx.Graph(); W = {}
    def e(u, v, w):
        assert not G.has_edge(u, v); G.add_edge(u, v); W[frozenset((u, v))] = w
    Lam = T + 3
    for rail in 'AB':
        prev = 's'
        for i in range(1, n + 1):
            p, pp = (rail, 'p', i), (rail, "p'", i)
            e(prev, p, Lam if i == 1 else 4)              # end spacer / spacer
            e(p, pp, 2)                                   # sigma
            e(p, (rail, 'm', i), xs[i - 1] + 1); e((rail, 'm', i), pp, xs[i - 1] + 1)   # lambda
            prev = pp
        e(prev, 't', Lam)
    base = 2 * Lam + 2 * n + 4 * (n - 1)
    Wg = base + 2 * T
    heavy = set()
    for i in range(1, n + 1):
        for j in range(copies):
            r = ('rung', i, j); e(('A', "p'", i), r, T); e(r, ('B', "p'", i), T)
            q = ('q', i, j); e(('B', 'p', i), q, 2 * T + 7); heavy.add(frozenset((('B', 'p', i), q)))
            e(q, ('A', 'p', i), 2)
    for j in range(copies):
        e('s', ('s', j), 1); e(('s', j), ('t', j), Wg + 2); e(('t', j), 't', 1)
        heavy.add(frozenset((('s', j), ('t', j))))
    return G, W, n, T


def violated(G, W, S, increase_only):
    """Return a broken cycle (edge set) not hit by S, or None."""
    H = G.copy()
    H.remove_edges_from([tuple(k) for k in S])
    for (u, v) in G.edges:
        k = frozenset((u, v))
        if not increase_only and k in S:
            continue
        had = H.has_edge(u, v)
        if had:
            H.remove_edge(u, v)
        try:
            d, path = nx.single_source_dijkstra(H, u, v, cutoff=W[k], weight=lambda a, b, dd: W[frozenset((a, b))])
        except nx.NetworkXNoPath:
            d = None
        if had:
            H.add_edge(u, v)
        if d is not None and d < W[k]:
            return frozenset([k] + [frozenset((path[i], path[i + 1])) for i in range(len(path) - 1)]), k
    return None


def optimum(G, W, increase_only, limit):
    cycles = []
    while True:
        m = cp_model.CpModel()
        cand = sorted({x for c, h in cycles for x in c if not (increase_only and x == h)}, key=str)
        x = {k: m.NewBoolVar('') for k in cand}
        for c, h in cycles:
            m.AddBoolOr([x[k] for k in c if not (increase_only and k == h)])
        m.Minimize(sum(x.values()) if x else 0)
        s = cp_model.CpSolver(); s.parameters.num_workers = 8
        assert s.Solve(m) == cp_model.OPTIMAL
        val = round(s.ObjectiveValue())
        if val > limit:
            return val
        S = {k for k in cand if s.Value(x[k])}
        v = violated(G, W, S, increase_only)
        if v is None:
            return val
        cycles.append(v)


def partition_yes(xs):
    T = sum(xs) // 2
    return any(sum(c) == T for r in range(len(xs) + 1) for c in itertools.combinations(xs, r))


if __name__ == '__main__':
    rng = random.Random(7)
    inst = [[3, 1, 1, 2, 1], [1, 1, 1, 5], [2, 2, 2, 2, 2, 2], [5, 4, 3, 2, 2], [7, 3, 2, 2, 1, 1],
            [6, 1, 1, 1, 1], [4, 4, 3, 3, 2], [9, 5, 2, 2]]
    while len(inst) < 24:
        xs = [rng.randint(1, 9) for _ in range(rng.randint(3, 6))]
        if sum(xs) % 2 == 0:
            inst.append(xs)
    ok = True
    for xs in inst:
        G, W, n, T = build(xs)
        yes = partition_yes(xs)
        io = optimum(G, W, True, n)
        mr = optimum(G, W, False, n)
        good = ((io == n) == yes) and ((mr == n) == yes) and io >= n and mr >= n
        ok &= good
        print(f"x={xs!s:24s} n={n} partition={'yes' if yes else 'no ':3s} IOMR_opt={io:2d} MR_opt={mr:2d} "
              f"(>n means >n)  {'OK' if good else 'FAIL'}"); sys.stdout.flush()
    print('ALL OK' if ok else 'SOME FAILURE')
