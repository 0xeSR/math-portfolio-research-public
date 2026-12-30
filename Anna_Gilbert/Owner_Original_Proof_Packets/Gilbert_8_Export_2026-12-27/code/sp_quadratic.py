"""Counterexamples to both linear profile conjectures. See metric_repair_note.md §D."""
from itertools import combinations
from sp_dp import Node, solve


def path(r, d):
    assert 0 <= r < d and (d-r)%2 == 0
    return Node('S', [Node('E', w=(d+r)//2), Node('E', w=(d-r)//2)])


def example(n, mode):
    t, h = 2*n, 2*(n+1)
    l = n*h
    a = [path(l*i, 10*l*n) for i in range(1,n+1)]
    a += [path(0, l*n+h*i) for i in range(1,n+1)]
    b = [path(0, t*i) for i in range(1,n+1)]
    tree = Node('S', [Node('P', a), Node('P', b)])
    c = n-1
    expect = set()
    for i in range(c+1):
        for j in range(c-i+1):
            k = c-i-j
            expect.add((l*n+h*(j+1)+t*(k+1), l*(n-i)-t*(k+1)))
    actual = solve(tree, mode, c, dict(max_total=0, max_frontier=0))
    assert set(actual[c]) == expect
    assert len({d for d,r in expect}) == n*(n+1)//2
    assert len({n*d-r for d,r in expect}) == 1
    assert len(expect) > 3*n-1
    print(mode, 'n', n, 'edges', 6*n, 'cost', c, 'linear bound', 3*n-1,
          'frontier', len(expect))
    return tree, expect


def independent_check(tree, expect, n):
    # MR: deleting either edge disables a branch. Enumerate all branch
    # subsets through budget n-1, with no pruning or calls to the DP.
    paths = [tuple(e.w for e in p.kids) for side in tree.kids for p in side.kids]
    candidates = set()
    for c in range(n):
        for gone in combinations(range(3*n), c):
            left = [p for j,p in enumerate(paths[:2*n]) if j not in gone]
            right = [p for j,p in enumerate(paths[2*n:], 2*n) if j not in gone]
            a, b = min(map(sum,left)), min(map(sum,right))
            r = max(abs(x-y) for x,y in left)
            assert r <= a
            candidates.add((a+b,r-b))
    best, frontier = float('inf'), set()
    for d,r in sorted(candidates, key=lambda p:(-p[0],p[1])):
        if r < best:
            frontier.add((d,r))
            best = r
    assert frontier == expect
    print('Independent MR branch enumeration passed')


if __name__ == '__main__':
    independent_check(*example(6, 'MR'), 6)
    for size in (12, 16, 20):
        for variant in ('MR','IOMR'):
            example(size, variant)
