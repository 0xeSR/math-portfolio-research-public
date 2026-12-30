"""Q8. Direct, exact-rational averages on the connected graph atlas."""
from fractions import Fraction
from itertools import combinations, product
import networkx as nx


def check(graph):
    n = len(graph)
    d = max(dict(graph.degree).values())
    alpha = min(
        Fraction(sum((u in subset) != (v in subset) for u, v in graph.edges), k)
        for k in range(1, n // 2 + 1) for subset in combinations(graph, k)
    )
    assert alpha > 0
    dist = dict(nx.all_pairs_shortest_path_length(graph))
    twice = 0
    for a, b, c, e in product(graph, repeat=4):
        _, middle, largest = sorted((
            dist[a][b] + dist[c][e],
            dist[a][c] + dist[b][e],
            dist[a][e] + dist[b][c],
        ))
        twice += largest - middle
    mean = Fraction(twice, 2 * n**4)
    assert mean <= 9 * d / alpha, (graph.edges, mean, d, alpha)
    return mean


def main():
    graphs = [g for g in nx.graph_atlas_g() if 2 <= len(g) <= 7 and nx.is_connected(g)]
    assert len(graphs) == 995  # 1, 2, 6, 21, 112, 853 connected graphs
    means = [check(g) for g in graphs]
    print(f"PASS {len(graphs)} connected graphs on 2 to 7 vertices, up to isomorphism")
    print(f"All {sum(len(g)**4 for g in graphs)} ordered quadruples with replacement, exact cut minima")
    print(f"Maximum observed mean four-point defect {max(means)}")


if __name__ == "__main__":
    main()
