"""Literal Python copy of the definitions in lean/MonomialFactor.lean, compared with the Markov chain itself (u = 0).
For each n: enumerate all sequences of labelled rows with IsQueue, check that their number is prod C(n,r), that the sum of
prod x_i^expo_i over all queues with a given last row is the stationary weight, and that the minimal exponents are sums of alpha.
Standard library only. usage: python3 check_lean_definitions.py n   (n = 3, 4, 5)"""
import itertools, random, sys, os
from fractions import Fraction as Q
from math import comb
from collections import defaultdict
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import verify as vf
n=int(sys.argv[1]); up=lambda x,y:(y-x)%n
def alpha(p,r): return sum(1 for v in range(n) if 0<up(p[r+1],v)<up(p[r+1],p[r]) and all(p[j]!=v for j in range(1,r+2)))
def is_step(m,a,b): return all(up(b[s],a[s])<=up(b[j],a[s]) for s in range(1,m+1) for j in range(s,m+2))
def trav(m,a,b,s): return {v for v in range(n) if up(v,a[s])<up(b[s],a[s]) and all(b[j]!=v for j in range(1,m+2))}
def z(p,R,s): return len(trav(R-1,p[R-1],p[R],s)-set().union(*[trav(R-1,p[R-1],p[R],j) for j in range(1,s)]))
def expo(M,p,i): return sum(n-R-z(p,R,i) for R in range(i+1,M+1))+sum(z(p,i,j) for j in range(1,i))
rows={R:[(None,)+q for q in itertools.permutations(range(n),R)] for R in range(1,n)}
nxt={R:{a:[b for b in rows[R+1] if is_step(R,a,b)] for a in rows[R]} for R in range(1,n-1)}
random.seed(n); x={p:Q(random.randint(1,10**4)) for p in range(1,n+1)}; o={h:Q(0) for h in range(1,n+1)}
tot=defaultdict(lambda:Q(0)); low={}; cnt=0
def go(p,R):
    global cnt
    if R==n-1:
        cnt+=1; E=[expo(n-1,p,i) for i in range(1,n)]; w=p[n-1]; t=Q(1)
        for i,e in enumerate(E,1): t*=x[i]**e
        tot[w]+=t; low[w]=[min(a,b) for a,b in zip(low.get(w,E),E)]; return
    for b in nxt[R][p[R]]: go({**p,R+1:b},R+1)
for a in rows[1]: go({1:a},1)
want=1
for r in range(1,n): want*=comb(n,r)
assert cnt==want
psi=vf.stationary(n,x,o)
for w in rows[n-1]:
    word=tuple({q:l for l,q in enumerate(w) if l}.get(v,n) for v in range(n))
    assert tot[w]==psi[vf.rot(word)], w
    assert low[w]==[sum(alpha(w,r) for r in range(i,n-1)) for i in range(1,n)]
print('n=%d: %d queues; weights equal the stationary distribution; minimal exponents as in the theorem (%d last rows)'%(n,cnt,len(rows[n-1])))
