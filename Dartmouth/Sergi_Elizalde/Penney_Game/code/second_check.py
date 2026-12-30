"""Second, separately written check of the best replies for k = 3, 4, 5 (numpy only).
Different from rig.cpp in two ways: states are updated with cumulative sums, and the odds are obtained WITHOUT the cluster
identity, by adding up P(first at time n) and extrapolating the geometric tail.  Numerical check, not a proof.
usage: python3 second_check.py k M part parts"""
import sys
from itertools import permutations
import numpy as np
k, M, part, parts = map(int, sys.argv[1:5]); m = k - 1
P = list(permutations(range(1, k + 1)))
def st(w): s = sorted(w); return tuple(s.index(x) + 1 for x in w)
def claimed(a):
    """the theorem, for sigma or its complement"""
    def f(s):
        if k >= 4 and s == tuple(range(2, k + 1)) + (1,): return {4: (2, 1, 3, 4), 5: (2, 1, 3, 4, 5)}[k]
        if k == 5 and s == (1, 4, 2, 5, 3): return (1, 2, 4, 3, 5)
    c = lambda s: tuple(k + 1 - x for x in s)
    return f(a) or (f(c(a)) and c(f(c(a)))) or (a[-1],) + a[:-1]
# per step n -> n+1: tuples (b_2..b_m, q) of distinct ranks in 1..n+1
def tuples(n):
    g = np.indices((n,) * m).reshape(m, -1) + 1; ok = np.ones(g.shape[1], bool)
    for i in range(m):
        for j in range(i): ok &= g[i] != g[j]
    return g[:, ok]
steps = []
for n in range(m, M):
    t = tuples(n + 1); q = t[-1]; rest = t[:-1] - (t[:-1] > q)            # a_2..a_m, ranks before q arrived
    idx = np.zeros(t.shape[1], int)
    for r in rest: idx = idx * (n + 1) + r
    order = np.sort(t, axis=0); lo = np.vstack([np.zeros((1, t.shape[1]), int), order]); hi = np.vstack([order, np.full((1, t.shape[1]), n + 2)])
    up = lambda v: v - (v >= q)                                          # number of old ranks not above new rank v
    a = np.minimum(up(lo), n); b = np.minimum(up(hi - 1), n)
    code = np.zeros(t.shape[1], int)
    for i in range(m): code = code * k + (t <= t[i]).sum(0)
    out = np.zeros(t.shape[1], int)
    for r in t: out = out * (n + 2) + r
    steps.append((n, idx, a, b, code, out))
def pat(A):
    c = 0
    for x in st(A[1:]): c = c * k + x
    return c, A[0] - 1                                                   # pattern of last k-1 letters, gap of the first
def run(A, Bs):
    nb = len(Bs); f = np.zeros((nb, (m + 1) ** m)); t = tuples(m); j = np.zeros(t.shape[1], int)
    for r in t: j = j * (m + 1) + r
    f[:, j] = 1 / len(t[0]); pa = np.zeros((nb, M + 1)); pb = np.zeros((nb, M + 1)); ca, ga = pat(A); cb = [pat(B) for B in Bs]
    for n, idx, a, b, code, out in steps:
        C = np.cumsum(f.reshape(nb, n + 1, -1), axis=1)                   # sum over a_1 <= t, first axis is a_1
        C = C.transpose(0, 2, 1).reshape(nb, -1); g = lambda s, i, v: C[i, idx[s] * (n + 1) + v] if i is not None else C[:, idx[s] * (n + 1) + v]
        new = g(slice(None), None, np.full(len(idx), n)) / (n + 1); h = np.zeros((nb, (n + 2) ** m)); s = np.where(code == ca)[0]
        x = (g(s, None, b[ga][s]) - g(s, None, a[ga][s])) / (n + 1); new[:, s] -= x; pa[:, n + 1] = x.sum(1)
        for i, (c, gb) in enumerate(cb):
            s = np.where(code == c)[0]; x = (g(s, i, b[gb][s]) - g(s, i, a[gb][s])) / (n + 1); new[i, s] -= x; pb[i, n + 1] = x.sum()
        h[:, out] = new; f = h
    def total(p): r = p[:, -1] / p[:, -2]; return p.sum(1) + p[:, -1] * r / (1 - r)
    return total(pa), total(pb)
bad = 0; worst = 0; cnt = 0; i = 0
for A in P:
    if tuple(k + 1 - x for x in A) < A: continue
    i += 1
    if (i - 1) % parts != part: continue
    Bs = [B for B in P if B != A]; a, b = run(A, Bs); worst = max(worst, abs(a + b - 1).max()); o = b / a; r = np.argsort(-o); cnt += 1
    ok = Bs[r[0]] == claimed(A); bad += not ok; S = lambda B: ''.join(map(str, B))
    R = (A[-1],) + A[:-1]
    if not ok or R != Bs[r[0]] or k == 3: print(S(A), 'best', S(Bs[r[0]]), '%.5f' % o[r[0]], 'second', S(Bs[r[1]]), '%.5f' % o[r[1]], '| rotation', S(R), '%.5f' % o[Bs.index(R)], '' if ok else 'DIFFERS FROM THEOREM', flush=True)
print('k=%d part %d: %d patterns, %d differ from the theorem, |P(A)+P(B)-1| <= %.1e' % (k, part, cnt, bad, worst))
