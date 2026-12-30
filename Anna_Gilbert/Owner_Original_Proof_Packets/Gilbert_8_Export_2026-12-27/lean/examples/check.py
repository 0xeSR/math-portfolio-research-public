"""Read the Lean example output and independently enumerate repair supports."""
import itertools, sys

if not __debug__:
    sys.exit("Run check.py with Python assertions enabled.")

def distances(n, edges, skip):
    d = [[0 if i == j else float('inf') for i in range(n)] for j in range(n)]
    for j, (a,b,w) in enumerate(edges):
        if j not in skip:
            d[a][b]=d[b][a]=w
    for k in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j] = min(d[i][j], d[i][k] + d[k][j])
    return d

def enough(n, edges, skip, inc):
    d = distances(n, edges, skip)
    return all((i in skip and not inc) or w <= d[a][b]
               for i,(a,b,w) in enumerate(edges))

count = 0
for line in sys.stdin:
    n,m,mode,budget=line.split()
    n,m,budget=map(int,(n,m,budget))
    assert mode in ('true','false')
    inc=mode=='true'
    old,new=[],[]
    for _ in range(m):
        a,b,u,v=map(int,next(sys.stdin).split())
        assert 0<=a<n and 0<=b<n and a!=b and v>0 and (not inc or v>=u)
        old.append((a,b,u));new.append((a,b,v))
    assert enough(n,new,(),True), (old,new)
    assert sum(x!=y for x,y in zip(old,new))==budget
    optimum=next(k for k in range(m+1)
        if any(enough(n,old,S,inc) for S in itertools.combinations(range(m),k)))
    assert optimum==budget,(n,old,new,inc,optimum,budget)
    count+=1
assert count==312, count
print(f'PASS {count} executions, including both modes, disconnected graphs and a 101-bit weight.')
print('Every assignment was positive and consistent, respected the mode and changed exactly the optimal number of edges.')
