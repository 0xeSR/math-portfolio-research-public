"""Monte Carlo sanity check: average slimness of geodesic triangles in the giant component of
ER(n, lambda/n), compared with (1/2) log_lambda n.  Evidence only.

For a random triple x, y, z in the giant component, pick one geodesic per side (BFS parent pointers,
random tie-breaking), then slimness = max over the three sides of the max distance from a vertex
of that side to the union of the other two sides (multi-source BFS).
"""
import random, sys, math
from collections import deque
import numpy as np


def er_graph(n, lam, rng):
    m = rng.binomial(n * (n - 1) // 2, lam / n)
    u = rng.integers(0, n, size=int(m * 1.02) + 10)
    v = rng.integers(0, n, size=len(u))
    adj = [[] for _ in range(n)]
    seen = set()
    cnt = 0
    for a, b in zip(u.tolist(), v.tolist()):
        if a == b:
            continue
        k = (a, b) if a < b else (b, a)
        if k in seen:
            continue
        seen.add(k); adj[a].append(b); adj[b].append(a); cnt += 1
        if cnt >= m:
            break
    return adj


def bfs(adj, srcs, n):
    dist = [-1] * n
    dq = deque()
    for s in srcs:
        dist[s] = 0; dq.append(s)
    while dq:
        x = dq.popleft()
        for y in adj[x]:
            if dist[y] < 0:
                dist[y] = dist[x] + 1; dq.append(y)
    return dist


def geodesic(adj, dist_from_a, b, pyrng):
    # walk from b down to a choosing a random predecessor each step
    path = [b]
    x = b
    while dist_from_a[x] > 0:
        preds = [y for y in adj[x] if dist_from_a[y] == dist_from_a[x] - 1]
        x = pyrng.choice(preds)
        path.append(x)
    return path


def main(n, lam, trials, seed):
    rng = np.random.default_rng(seed); pyrng = random.Random(seed)
    adj = er_graph(n, lam, rng)
    # giant component
    comp = [-1] * n; best = None; cid = 0
    for s in range(n):
        if comp[s] >= 0:
            continue
        d = bfs(adj, [s], n)
        members = [i for i in range(n) if d[i] >= 0]
        for i in members:
            comp[i] = cid
        if best is None or len(members) > len(best):
            best = members
        cid += 1
        if len(best) > n / 2:
            break
    giant = best
    slims, sides = [], []
    for _ in range(trials):
        x, y, z = (pyrng.choice(giant) for _ in range(3))
        dx, dy = bfs(adj, [x], n), bfs(adj, [y], n)
        Sxy = geodesic(adj, dx, y, pyrng); Sxz = geodesic(adj, dx, z, pyrng); Syz = geodesic(adj, dy, z, pyrng)
        s = 0
        for side, others in ((Sxy, Sxz + Syz), (Sxz, Sxy + Syz), (Syz, Sxy + Sxz)):
            d = bfs(adj, others, n)
            s = max(s, max(d[v] for v in side))
        slims.append(s); sides += [len(Sxy) - 1, len(Sxz) - 1, len(Syz) - 1]
    L = math.log(n) / math.log(lam)
    print(f"lambda={lam:4.2f} n={n:7d} giant={len(giant)/n:.3f} mean side={np.mean(sides):6.2f} "
          f"mean slim={np.mean(slims):6.2f} (sd {np.std(slims):4.2f})  0.5*log_lambda n={L/2:6.2f}  "
          f"ratio slim/(0.5 log_lambda n)={np.mean(slims)/(L/2):.3f}")
    sys.stdout.flush()


if __name__ == '__main__':
    for lam in (1.5, 2.0, 3.0, 4.67):
        for n in (10000, 40000, 160000):
            main(n, lam, 60, 1)
