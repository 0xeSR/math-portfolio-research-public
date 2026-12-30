"""Q4. Check the replicated, length-bounded cut gadget of CliqueCut.lean on small examples."""
from itertools import combinations, product
from collections import Counter
from random import Random
from ortools.sat.python import cp_model


def check(k, edges, colors):
    m = max(map(len, edges.values()))
    # Repetition pads the lists while preserving each admissible endpoint pair.
    E = {ij: (es * m)[:m] for ij, es in edges.items()}
    A = (m + 1)**2
    limit = m + A + 4
    budget = 2 * (k + 1) * len(E) + k
    model = cp_model.CpModel()
    dist = {}
    deleted = []

    # A gap > limit is equivalent to a feasible integer potential with this gap.
    # Use the truncated distance from s for the forward direction, and telescope
    # the difference along surviving paths for the reverse direction.
    def at(v):
        if v not in dist:
            dist[v] = model.NewIntVar(0, limit + 1, "")
        return dist[v]

    def add(u, v, length=1, soft=False):
        inequalities = [model.Add(at(a) - at(b) <= length) for a, b in [(u, v), (v, u)]]
        if soft:
            flag = model.NewBoolVar("")
            deleted.append(flag)
            for rule in inequalities:
                rule.OnlyEnforceIf(flag.Not())

    model.Add(at("s") == 0)
    model.Add(at("t") == limit + 1)
    for ij, es in E.items():
        for copy in range(k + 1):
            def node(r):
                return ("chain", ij, copy, r)
            add("s", node(0), 2)
            add(node(2 * m + 1), "t", 2)
            for r in range(1, 2 * m + 2):
                add(node(r - 1), node(r), soft=True)
            for r in range(1, m + 1):
                add(node(r - 1), node(r), r + 1)
                for end in es[r - 1]:
                    add(node(m + r), end, A + 1 - 2 * r)
            for j in range(1, m + 2):
                add(node(j - 1), node(m + j), A)
    for color in colors:
        for vertex in color:
            add(vertex, "t", soft=True)
    model.Add(sum(deleted) <= budget)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.max_time_in_seconds = 20
    status = solver.Solve(model)
    assert status in (cp_model.OPTIMAL, cp_model.INFEASIBLE)
    clique = any(all((x[i], x[j]) in es for (i, j), es in edges.items()) for x in product(*colors))
    assert clique == (status == cp_model.OPTIMAL), (k, E)
    return clique


def main():
    rng = Random(119)
    counts = Counter()
    for k in (2, 3):
        colors = [[(i, x) for x in range(2)] for i in range(k)]
        for _ in range(16):
            edges = {ij: rng.sample(list(product(*(colors[i] for i in ij))), rng.randint(1, 2))
                     for ij in combinations(range(k), 2)}
            counts[check(k, edges, colors)] += 1
    assert counts[True] and counts[False]
    print(f"PASS {sum(counts.values())} replicated cut gadgets, k in 2 to 3")
    print(f"{counts[True]} yes and {counts[False]} no, exact cut threshold compared with clique enumeration")
    print("Hard paths compressed to their lengths. The subsequent conversion to repair is separate.")


if __name__ == "__main__":
    main()
