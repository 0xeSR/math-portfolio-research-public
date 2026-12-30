"""Exact treewidth (and pathwidth) of small graphs by dynamic programming over vertex subsets.

treewidth: TW(S) = min_{v in S} max(TW(S - v), |Q(S - v, v)|) (Bodlaender et al. 2006/2012),
where Q(S, v) = vertices outside S + v reachable from v through S.
pathwidth: vertex separation number, PW(S) = min_{v in S} max(PW(S - v), |N_out(S)|) with
N_out(S) = vertices outside S adjacent to S (Kinnersley 1992).
"""
import sys
from functools import lru_cache
import networkx as nx


def exact_tw(G):
    nodes = list(G.nodes)
    n = len(nodes)
    idx = {v: i for i, v in enumerate(nodes)}
    adj = [0] * n
    for u, v in G.edges:
        adj[idx[u]] |= 1 << idx[v]
        adj[idx[v]] |= 1 << idx[u]
    full = (1 << n) - 1

    def q(S, v):
        # vertices w not in S, w != v, reachable from v via paths with internal vertices in S
        seen = 1 << v
        frontier = 1 << v
        reach_out = 0
        while frontier:
            nxt = 0
            f = frontier
            while f:
                b = f & -f
                i = b.bit_length() - 1
                f ^= b
                nb = adj[i] & ~seen
                seen |= nb
                reach_out |= nb & ~S
                nxt |= nb & S
            frontier = nxt
        return bin(reach_out & ~(1 << v)).count('1')

    best = {0: -1}
    # iterate subsets by size
    from itertools import combinations
    layer = {0: -1}
    for k in range(1, n + 1):
        new = {}
        for S, val in layer.items():
            rest = full & ~S
            r = rest
            while r:
                b = r & -r
                v = b.bit_length() - 1
                r ^= b
                T = S | b
                c = max(val, q(S, v))
                if c < new.get(T, 10 ** 9):
                    new[T] = c
        layer = new
    return layer[full]


def exact_pw(G):
    nodes = list(G.nodes)
    n = len(nodes)
    idx = {v: i for i, v in enumerate(nodes)}
    adj = [0] * n
    for u, v in G.edges:
        adj[idx[u]] |= 1 << idx[v]
        adj[idx[v]] |= 1 << idx[u]
    full = (1 << n) - 1
    layer = {0: 0}
    for k in range(1, n + 1):
        new = {}
        for S, val in layer.items():
            rest = full & ~S
            r = rest
            while r:
                b = r & -r
                v = b.bit_length() - 1
                r ^= b
                T = S | b
                nb = 0
                t = T
                while t:
                    bb = t & -t
                    nb |= adj[bb.bit_length() - 1]
                    t ^= bb
                cost = bin(nb & ~T).count('1')
                c = max(val, cost)
                if c < new.get(T, 10 ** 9):
                    new[T] = c
        layer = new
    return layer[full]


def gilbert_pw6(n):
    """The weighted graph of Thm (bounded pathwidth hardness) in arXiv:2607.29649 (topology only)."""
    G = nx.Graph()
    A1 = lambda i: ('a1', i)
    A2 = lambda i: ('a2', i)
    for i in range(1, n + 1):
        b1, b2, c1, c2 = ('b1', i), ('b2', i), ('c1', i), ('c2', i)
        G.add_edges_from([(A1(i - 1), b1), (b1, b2), (b2, A2(i)), (A1(i - 1), c1), (c1, c2), (c2, A2(i)),
                          (b1, c1), (b2, c2), (A2(i - 1), A1(i)), (A2(i - 1), b2), (b1, A1(i)),
                          (A2(i - 1), c2), (c1, A1(i))])
    G.add_edges_from([(A1(0), A1(n)), (A2(0), A2(n))])
    return G


if __name__ == '__main__':
    for n in (2, 3):
        G = gilbert_pw6(n)
        print('paper construction n=%d: |V|=%d |E|=%d  treewidth=%d  pathwidth=%d' %
              (n, G.number_of_nodes(), G.number_of_edges(), exact_tw(G), exact_pw(G)))
        sys.stdout.flush()
