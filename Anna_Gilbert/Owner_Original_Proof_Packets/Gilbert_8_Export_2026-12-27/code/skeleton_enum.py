"""Exhaustive skeleton test for degree-3 gadgets (single selection edge e_U = ab).

(R2) needs, for each port p_y, a broken cycle C_y = ab + P_y where P_y is a b-a path with exactly one
heavy edge and at most L-1 light edges, so |P_y| <= L; p_y lies on P_y and on no other P_y'.
All three ports must lie on one face of the gadget, hence on one face of the subgraph
Q = ab + P_1 + P_2 + P_3.  Three edges lie on a common face of some plane embedding of Q iff the graph
obtained by subdividing them (new vertices t1, t2, t3) and adding a vertex X adjacent to t1, t2, t3 is
planar.  We enumerate all triples of b-a paths with 2..L edges (internal vertices from a pool, so
paths may share vertices and edges) and all admissible port choices.
"""
import itertools, sys
import networkx as nx


def paths(L, pool):
    out = []
    for k in range(2, L + 1):
        for mids in itertools.permutations(pool, k - 1):
            out.append(('b',) + mids + ('a',))
    return out


def edges(p):
    return [frozenset((p[i], p[i + 1])) for i in range(len(p) - 1)]


def ok_triple(P, L):
    E = [set(edges(p)) for p in P]
    if len({frozenset(e) for e in E}) < 3:
        return None
    ab = frozenset(('a', 'b'))
    for e in E:
        if ab in e:
            return None
    choices = []
    for i in range(3):
        priv = [e for e in E[i] if all(e not in E[j] for j in range(3) if j != i)]
        if not priv:
            return None
        choices.append(priv)
    Q = nx.Graph()
    Q.add_edge('a', 'b')
    for e in E:
        for x in e:
            pass
        for f in e:
            Q.add_edge(*tuple(f))
    for ports in itertools.product(*choices):
        R = Q.copy()
        for i, pe in enumerate(ports):
            u, v = tuple(pe)
            R.remove_edge(u, v)
            t = ('t', i)
            R.add_edge(u, t); R.add_edge(t, v); R.add_edge(t, 'X')
        if nx.check_planarity(R)[0]:
            return ports
    return False


def run(L):
    pool = list(range(1, 3 * (L - 1) + 1))
    ps = paths(L, pool)
    seen = 0; found = None
    # canonical: reduce symmetry by requiring internal labels to appear in increasing first-use order
    def canonical(P):
        order = {}
        for p in P:
            for v in p[1:-1]:
                if v not in order:
                    order[v] = len(order) + 1
        return all(order[v] == v for v in order)
    for P in itertools.combinations(ps, 3):
        if not canonical(P):
            continue
        r = ok_triple(P, L)
        if r is None:
            continue
        seen += 1
        if r:
            found = (P, r)
            break
    print(f"L={L}: admissible skeletons checked={seen}; ports-on-one-face skeleton found: {found is not None}")
    if found:
        print("   paths:", found[0], " ports:", [tuple(sorted(map(str, p))) for p in found[1]])
    sys.stdout.flush()


if __name__ == '__main__':
    for L in (2, 3, 4):
        run(L)
