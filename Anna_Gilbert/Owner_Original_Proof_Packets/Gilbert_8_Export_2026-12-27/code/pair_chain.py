"""Exact MR/IOMR transfer across a chain of pieces with two-vertex interfaces.

A piece is (networkx.Graph, output pair). Each edge has integer attribute w.
The previous output pair is the entire intersection with the processed prefix.
Use None as the final output pair. Each actual edge belongs to just one piece.
"""
from itertools import combinations
import random

import networkx as nx
from sp_dp import INF, pareto
from tw3_partition import optimum


def routes(g, pair):
    return [tuple(frozenset(e) for e in path)
            for path in nx.all_simple_edge_paths(g, *pair)]


def signed(path, weights, modified, io):
    """Minimum ordinary length and maximum marked excess on one simple path."""
    removed = modified.intersection(path)
    length = sum(weights[e] for e in path)
    if not removed:
        return length, 2*max(weights[e] for e in path)-length
    if io and len(removed) == 1:
        return INF, 2*weights[next(iter(removed))]-length
    return INF, -INF


def profile(paths, weights, modified, io):
    vals = [signed(p, weights, modified, io) for p in paths]
    return min((d for d,r in vals), default=INF), max((r for d,r in vals), default=-INF)


def solve(pieces, io):
    front = {0: [(INF, -INF)]}
    inp = None
    seen = set()
    for g, out in pieces:
        assert seen.intersection(g) == set(inp or ())
        seen.update(g)
        w = {frozenset(e): g.edges[e]['w'] for e in g.edges}
        cycles = [tuple(frozenset(e) for e in zip(c, c[1:]+c[:1]))
                  for c in nx.simple_cycles(g)]
        cross = routes(g, inp) if inp else []
        direct = routes(g, out) if out else []
        via = []
        if inp and out:
            marker = object()
            h = g.copy()
            h.add_edges_from([(inp[0],marker),(marker,inp[1])])
            via = [tuple(e for e in p if marker not in e) for p in routes(h, out)
                   if any(marker in e for e in p)]
        raw = {}
        for cost in range(len(w)+1):
            for choice in combinations(w, cost):
                mods = set(choice)
                if any(signed(p,w,mods,io)[1] > 0 for p in cycles):
                    continue
                u,v = profile(cross,w,mods,io)
                a,c = profile(direct,w,mods,io)
                b,z = profile([p for p in via if p],w,mods,io)
                if () in via:
                    b = 0
                for old, pts in front.items():
                    for d,r in pts:
                        if d >= v and r <= u:
                            raw.setdefault(old+cost, []).append(
                                (min(a,d+b), max(c,r-b,z-d)))
        front = {cost:pareto(pts) for cost,pts in raw.items()}
        inp = out
    assert inp is None
    return min(front)


def test():
    rng = random.Random(2026)
    trials = 0
    for t in range(60):
        count = rng.randint(2,5)
        g = nx.Graph()
        pieces = []
        pair = (0,1)
        for i in range(count):
            vertices = [*pair, 2*i+2, 2*i+3]
            part = nx.Graph()
            part.add_nodes_from(vertices)
            for u,v in combinations(vertices,2):
                if not g.has_edge(u,v) and (t%3 == 0 or rng.random()<0.78):
                    part.add_edge(u,v,w=rng.randint(1,2**40 if t%2 else 20))
            pair = tuple(rng.sample(vertices,2))
            pieces.append((part, pair if i < count-1 else None))
            g = nx.compose(g,part)
        weights = {frozenset(e): g.edges[e]['w'] for e in g.edges}
        for io in (False,True):
            assert solve(pieces,io) == optimum(g,weights,io,len(weights))
            trials += 1
    print(f'{trials} exact comparisons passed on 60 chains of 2 to 5 bags, both repair modes')


if __name__ == '__main__':
    test()
