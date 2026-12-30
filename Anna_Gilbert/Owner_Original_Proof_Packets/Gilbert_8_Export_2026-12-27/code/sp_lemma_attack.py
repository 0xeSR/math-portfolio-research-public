"""Annealing aimed at violating L3: |F_N(c)| <= (#parallel nodes in N) + 1."""
import sys, os, random, math, copy
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sp_dp import combine, Node, INF
from sp_anneal import mutate, size
def npar(nd):
    return 0 if nd.kind == 'E' else (nd.kind == 'P') + sum(npar(k) for k in nd.kids)
def score(nd, budget, acc):
    if nd.kind == 'E':
        return {0: [(nd.w, nd.w)], 1: [(INF, nd.w)]}
    Fs = [score(k, budget, acc) for k in nd.kids]
    F = Fs[0]
    for G2 in Fs[1:]:
        F = combine(F, G2, nd.kind, budget)
    k = npar(nd) + 1
    for c, P in F.items():
        acc[0] = max(acc[0], len(P) - k)
    return F
best_overall = -99
for seed in range(6):
    rng = random.Random(100 + seed)
    t = Node('S', [Node('P', [Node('E', w=5), Node('E', w=9)]), Node('P', [Node('E', w=7), Node('E', w=3)])])
    acc = [-99]; score(t, size(t), acc); cur = acc[0]; T = 1.0
    for s in range(2500):
        cand = mutate(t, rng, 36)
        a = [-99]; score(cand, size(cand), a)
        if a[0] >= cur or rng.random() < math.exp((a[0] - cur) / max(T, 1e-3)):
            t, cur = cand, a[0]
        T *= 0.998
        if cur > 0:
            print('VIOLATION found: excess', cur, 'size', size(t)); break
    best_overall = max(best_overall, cur)
    print(f'seed {seed}: best excess over bound = {cur}'); sys.stdout.flush()
print('max excess (|F| - (#P + 1)) found:', best_overall)
