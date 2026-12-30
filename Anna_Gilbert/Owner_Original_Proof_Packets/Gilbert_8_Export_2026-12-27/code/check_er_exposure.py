"""Exact finite checks of two exposure arguments in the Q6 proof.

Only the Python standard library is needed. Bits use lexicographic unordered
edge order. The calculations use integer weights for p=2/5. No
estimate on asymptotic probabilities is inferred from these small graphs.
"""
from fractions import Fraction
from itertools import combinations, product
from functools import lru_cache

N = 5
EDGES = list(combinations(range(N), 2))
MASKS = range(1 << len(EDGES))
BITS = tuple(1 << j for j in range(len(EDGES)))
VERTICES = range(N)
FULL = (1 << N) - 1

def wires(u, v):
    return sum(bit for bit, (x, y) in zip(BITS, EDGES)
               if ((u >> x) & (v >> y) | (u >> y) & (v >> x)) & 1)

@lru_cache(None)
def search(graph, seed):
    seen = layer = seed
    forest = 0
    levels = [(seen, layer, forest)]
    for _ in VERTICES:
        add = 0
        for bit, (u, v) in zip(BITS, EDGES):
            if not bit & graph:
                continue
            if layer & (1 << v):
                u, v = v, u
            if layer & (1 << u) and not (seen | add) & (1 << v):
                add |= 1 << v
                forest |= bit
        seen |= add
        layer = add
        levels.append((seen, layer, forest))
    return levels

def pool(graph, x, r):
    seen, layer, _ = search(graph, 1 << x)[r]
    return wires(layer, FULL ^ seen)

def meeting(graph, x, y, r, t):
    u, a, _ = search(graph, 1 << x)[r]
    v, b, _ = search(graph, 1 << y)[t]
    return 0 if u & v else wires(a, b)

def subsets(bits):
    u = bits
    while True:
        yield u
        if u == 0:
            return
        u = (u - 1) & bits

def check():
    assert __debug__, 'Run with assertions enabled'
    flips = bridges = forests = thinnings = 0
    mass = [Fraction(2**g.bit_count() * 3**(len(EDGES)-g.bit_count()), 5**len(EDGES))
            for g in MASKS]
    assert sum(mass) == 1
    tilted = [Fraction(0) for _ in VERTICES]
    for graph in MASKS:
        for x, r in product(VERTICES, repeat=2):
            eligible = pool(graph, x, r)
            for bit in BITS:
                if eligible & bit:
                    assert pool(graph ^ bit, x, r) == eligible
                    flips += 1
            if x == 0:
                # exp(s) = 2. With p = 2/5 the normalizer is 7/5.
                tilted[r] += (mass[graph] * 2**(eligible & graph).bit_count()
                              * Fraction(5, 7)**eligible.bit_count())
        for x, y in combinations(VERTICES, 2):
            for r, t in product(VERTICES, repeat=2):
                eligible = meeting(graph, x, y, r, t)
                for bit in BITS:
                    if eligible & bit:
                        assert meeting(graph ^ bit, x, y, r, t) == eligible
                        bridges += 1
        for seed in range(1, FULL + 1):
            levels = search(graph, seed)
            for r in VERTICES:
                u = levels[r][0]
                v, _, witness = levels[r + 1]
                forced = wires(u, FULL ^ v)
                assert witness & graph == witness
                assert not graph & forced
                assert witness.bit_count() == v.bit_count() - seed.bit_count()
                forests += 1
                for remainder in subsets(graph ^ witness):
                    thinner = search(witness | remainder, seed)
                    assert thinner[r][0] == u and thinner[r + 1][0] == v
                    thinnings += 1
    assert tilted == [1] * N
    print('PASS', len(MASKS), 'labelled simple graphs on five vertices')
    print('Eligible bit flips preserving the full frontier pool:', flips)
    print('Eligible bit flips preserving the two-ball pool:', bridges)
    print('Exact tilted mass at root zero for each radius:', *tilted)
    print('Forest checks over all nonempty seed sets and five radii:', forests)
    print('Thinned subgraphs preserving both required balls:', thinnings)

if __name__ == '__main__':
    check()
