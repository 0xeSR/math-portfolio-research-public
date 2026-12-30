"""Q1. Independently assemble the weight-1/6 graph and check every small planar host."""
from itertools import combinations
import networkx as nx
from ortools.sat.python import cp_model


def cover_number(host):
    for size in range(len(host) + 1):
        for chosen in combinations(host, size):
            if all(u in chosen or v in chosen for u, v in host.edges):
                return size
    raise AssertionError("cover enumeration failed")


def assemble(host, embedding):
    graph = nx.Graph()
    ports = {}
    for v in host:
        for i in range(6):
            graph.add_edge((v, i), (v, i + 1), weight=1)
        graph.add_edge((v, 0), (v, 6), weight=6)
        for u, (i, j) in zip(embedding.neighbors_cw_order(v), [(1, 3), (3, 6), (6, 1)]):
            a, b = (v, i), (v, j)
            ports[v, u] = (a, b)
            graph.add_edge(a, b, weight=1)
    for u, v in host.edges:
        u, v = sorted((u, v))
        a, b = ports[u, v]
        c, d = ports[v, u]
        nx.add_path(graph, [b, (u, v, 0), (u, v, 1), c], weight=1)
        graph.add_edge(a, d, weight=6)
    return graph


def optimal_support(graph, increase):
    # Every broken cycle uses one heavy edge and at most five unit edges.
    unit = nx.Graph()
    unit.add_nodes_from(graph)
    unit.add_edges_from((u, v) for u, v, w in graph.edges(data="weight") if w == 1)
    mdl = cp_model.CpModel()
    used = {frozenset((u, v)): mdl.NewBoolVar("") for u, v in graph.edges}
    for u, v, w in graph.edges(data="weight"):
        if w != 6:
            continue
        for path in nx.all_simple_paths(unit, u, v, cutoff=5):
            candidates = [used[frozenset(e)] for e in zip(path, path[1:])]
            if not increase:
                candidates.append(used[frozenset((u, v))])
            mdl.AddBoolOr(candidates)
    mdl.Minimize(sum(used.values()))
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    assert solver.Solve(mdl) == cp_model.OPTIMAL
    return round(solver.ObjectiveValue())


def main():
    total = 0
    for host in nx.graph_atlas_g():
        if not (2 <= len(host) <= 6 and nx.is_connected(host)):
            continue
        if max(dict(host.degree).values()) > 3:
            continue
        planar, embedding = nx.check_planarity(host)
        if not planar:
            continue
        graph = assemble(host, embedding)
        assert nx.check_planarity(graph)[0], host.edges
        assert len(graph) <= 13 * len(host)
        target = host.number_of_edges() + cover_number(host)
        for mode in (False, True):
            assert optimal_support(graph, mode) == target, (host.edges, mode)
        total += 1
    assert total > 0
    print(f"PASS {total} connected planar subcubic hosts on 2 to 6 vertices, up to isomorphism")
    print(f"Planar targets, size bound and {2 * total} exact support optima in the two modes")


if __name__ == "__main__":
    main()
