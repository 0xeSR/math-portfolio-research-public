#!/usr/bin/env python3
"""Exact integer purity certificate for the six-tag qubit witness.
Sai Suhas Rangineeni. Developed with AI assistance.
This checks the finite Gram inequalities, not the complete analytic theorem.
"""
from collections import defaultdict, Counter

amp = []
for i in range(8):
    for j in range(8):
        if i == j:
            continue
        amp.append(((i << 9) | (j << 6) | (i << 3) | j, 1))
        amp.append(((i << 9) | (j << 6) | (j << 3) | i, -1))

def take(x, positions):
    y = 0
    for p in positions:
        y = (y << 1) | ((x >> (11-p)) & 1)
    return y

def purity(mask):
    keep = [0, 1, 2] + [6+k for k in range(6) if mask >> k & 1]
    drop = [k for k in range(12) if k not in keep]
    col = defaultdict(list)
    for x, v in amp:
        col[take(x, drop)].append((take(x, keep), v))
    gram = defaultdict(int)
    for rows in col.values():
        for a, v in rows:
            for b, w in rows:
                gram[a, b] += v*w
    assert sum(v for (a, b), v in gram.items() if a == b) == 112
    return sum(v*v for v in gram.values())

def one_side(x):
    return (x & 7) == 0 or (x & 56) == 0

hist = Counter(purity(m) for m in range(1, 63)
               if not one_side(m) and not one_side(63 ^ m))
assert hist == {848: 6, 896: 12, 928: 12, 1024: 6}
assert max(hist)**2 * 128 < 112**4
print("EXACT PASS", dict(hist))

