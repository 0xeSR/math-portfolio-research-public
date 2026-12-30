"""Test candidate lemmas for the SP profile DP frontier, on random and annealed instances:
 (L1) series:   |F_S(c)| <= max over splits c1+c2=c of |F_1(c1)| + |F_2(c2)|
 (L2) parallel: |F_P(c)| <= max over splits of |F_1(c1)| + |F_2(c2)|
 (L3) global:   |F_N(c)| <= number of parallel nodes in N + 1
"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sp_dp import combine, Node, INF, random_sp
from sp_anneal import mutate, size
viol = {'L1': 0, 'L2': 0, 'L3': 0}; worst = {'L3': 0}
def npar(nd):
    return 0 if nd.kind == 'E' else (nd.kind == 'P') + sum(npar(k) for k in nd.kids)
def solve(nd, budget):
    if nd.kind == 'E':
        return {0: [(nd.w, nd.w)], 1: [(INF, nd.w)]}
    Fs = [solve(k, budget) for k in nd.kids]
    F = Fs[0]
    for G2 in Fs[1:]:
        H = combine(F, G2, nd.kind, budget)
        for c, P in H.items():
            bound = max(len(F.get(c1, [])) + len(G2.get(c - c1, [])) for c1 in range(c + 1))
            if len(P) > bound:
                viol['L1' if nd.kind == 'S' else 'L2'] += 1
        F = H
    k = npar(nd) + 1
    for c, P in F.items():
        worst['L3'] = max(worst['L3'], len(P) / k)
        if len(P) > k: viol['L3'] += 1
    return F
rng = random.Random(3); n = 0
while n < 300:
    r = random_sp(rng.randint(8, 40), rng, rng.choice([20, 1000, 2 ** 30]))
    if r is None: continue
    solve(r[0], size(r[0])); n += 1
print('random:', viol, 'max ratio for L3:', round(worst['L3'], 3))
t = Node('S', [Node('P', [Node('E', w=5), Node('E', w=9)]), Node('P', [Node('E', w=7), Node('E', w=3)])])
for s in range(1500):
    cand = mutate(t, rng, 40)
    before = dict(viol); solve(cand, size(cand))
    t = cand
print('random walk over structures/weights:', viol, 'max ratio for L3:', round(worst['L3'], 3))
