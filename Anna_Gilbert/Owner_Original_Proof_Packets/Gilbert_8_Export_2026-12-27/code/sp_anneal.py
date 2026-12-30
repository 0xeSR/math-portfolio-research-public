"""Simulated annealing over series-parallel trees AND weights to maximize the DP Pareto frontier.
Moves: change a weight (multiplicative or additive), replace a leaf by a small series or parallel
gadget, or collapse a subtree to a leaf.  Graph simplicity is not enforced (multigraph semantics are
fine for the DP; the question is only how large the frontier can get).  Objective: largest frontier
for one cost, with ties broken by the total size.
"""
import random, sys, os, math, copy
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sp_dp import solve, Node


def size(nd):
    return 1 if nd.kind == 'E' else sum(size(k) for k in nd.kids)


def nodes(nd, out):
    out.append(nd)
    for k in nd.kids:
        nodes(k, out)
    return out


def score(tree):
    m = size(tree)
    st = {'max_frontier': 0, 'max_total': 0}
    solve(tree, 'IOMR', m, st)
    return (st['max_frontier'], st['max_total'])


def rand_leaf(rng, scale):
    return Node('E', w=rng.randint(1, scale))


def mutate(tree, rng, mmax):
    t = copy.deepcopy(tree)
    ns = nodes(t, [])
    leaves = [n for n in ns if n.kind == 'E']
    r = rng.random()
    if r < 0.6 or size(t) >= mmax:
        e = rng.choice(leaves)
        if rng.random() < 0.5:
            e.w = max(1, int(e.w * rng.choice([0.25, 0.5, 0.8, 1.25, 2, 4])))
        else:
            e.w = max(1, e.w + rng.randint(-20, 20))
    elif r < 0.85:
        e = rng.choice(leaves)
        scale = max(2, e.w * 2)
        kind = rng.choice('SP')
        new = Node(kind, [Node('E', w=e.w), rand_leaf(rng, scale)])
        e.kind, e.kids, e.w = new.kind, new.kids, None
    else:
        inner = [n for n in ns if n.kind != 'E' and n is not t]
        if inner:
            n = rng.choice(inner)
            n.kind, n.kids, n.w = 'E', [], rng.randint(1, 1000)
    return t


def anneal(mmax, steps, seed):
    rng = random.Random(seed)
    t = Node('S', [Node('P', [rand_leaf(rng, 50), rand_leaf(rng, 50)]), Node('P', [rand_leaf(rng, 50), rand_leaf(rng, 50)])])
    cur = score(t); best = (cur, t)
    T = 1.0
    for s in range(steps):
        cand = mutate(t, rng, mmax)
        sc = score(cand)
        if sc >= cur or rng.random() < math.exp((sc[0] - cur[0]) / max(T, 1e-3)):
            t, cur = cand, sc
            if sc > best[0]:
                best = (sc, copy.deepcopy(cand))
        T *= 0.999
    return best


if __name__ == '__main__':
    for mmax in (10, 16, 24, 32, 48):
        res = [anneal(mmax, 2500, sd) for sd in range(4)]
        b = max(res, key=lambda x: x[0])
        print(f"m<= {mmax:3d}: best frontier per cost = {b[0][0]} (total {b[0][1]}), size {size(b[1])}"); sys.stdout.flush()
