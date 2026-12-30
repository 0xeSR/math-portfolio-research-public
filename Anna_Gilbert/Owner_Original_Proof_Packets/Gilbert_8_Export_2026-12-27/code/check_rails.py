"""Q2. Test the direct rail reduction and both bag certificates from the shorter proof."""
from itertools import combinations_with_replacement
import networkx as nx
from tw3_partition import partition_yes, optimum


def check_bags(graph, tree, bags, width):
    assert nx.is_tree(tree)
    assert max(map(len, bags.values())) <= width + 1
    assert set().union(*bags.values()) == set(graph)
    assert all(any({a, b} <= bag for bag in bags.values()) for a, b in graph.edges)
    for v in graph:
        assert nx.is_connected(tree.subgraph(i for i, bag in bags.items() if v in bag))


def construct(xs):
    m = len(xs)
    t = sum(xs) // 2
    end = t + 3
    large = 2 * end + 6 * (m - 1) + 2 + 2 * t
    graph = nx.Graph()
    graph.add_edge(0, "t", weight=large)
    spine = nx.path_graph(4 * m + 1)
    spine_bags = {j: {"t", *range(j, min(j + 3, 4 * m + 1))} for j in spine}
    path_bags = {j: set(bag) for j, bag in spine_bags.items()}
    tree = spine.copy()
    bags = spine_bags.copy()
    for i, x in enumerate(xs):
        u = 4 * i + 1
        graph.add_edge(u, u + 1, weight=2 * t + 6)
        graph.add_edge(u + 2, u + 3, weight=2 * t)
        for p in (u, u + 1):
            q, mid = p + 2, ("mid", p)
            graph.add_edge(p, q, weight=2)
            graph.add_edge(p, mid, weight=x + 1)
            graph.add_edge(mid, q, weight=x + 1)
            if i == 0:
                graph.add_edge(0, p, weight=end)
            if i == m - 1:
                graph.add_edge(q, "t", weight=end)
            else:
                graph.add_edge(q, p + 4, weight=4)
            tree.add_edge(p, mid)
            bags[mid] = {p, q, mid}
            path_bags[p].add(mid)
    assert len(graph) == 6 * m + 2
    assert nx.check_planarity(graph)[0]
    check_bags(graph, tree, bags, 3)
    check_bags(graph, spine, path_bags, 4)
    return graph


def main():
    worlds = [0, 0]
    for m in range(1, 5):
        for xs in combinations_with_replacement(range(1, 5), m):
            if sum(xs) % 2:
                continue
            graph = construct(xs)
            weights = {frozenset((a, b)): w for a, b, w in graph.edges(data="weight")}
            yes = partition_yes(xs)
            for increase in (False, True):
                value = optimum(graph, weights, increase, m)
                assert value >= m and ((value == m) == yes), (xs, value)
            worlds[yes] += 1
    print(f"PASS {sum(worlds)} sorted positive even-total inputs with 1 to 4 items in 1 to 4")
    print(f"{worlds[1]} yes and {worlds[0]} no, both modes, both widths, planarity and vertex count")


if __name__ == "__main__":
    main()
