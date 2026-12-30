# Balanced nesting of rich gadgets (Astra's quadratic family D5 at random scales/offsets).
import random, sys
from sp_dp import combine, Node, INF
from profile_tools import D5, m
def solve(nd,st):
    if nd.kind=='E': return {0:[(nd.w,nd.w)],1:[(INF,-INF)]}
    F=solve(nd.kids[0],st)
    for k in nd.kids[1:]: F=combine(F,solve(k,st),nd.kind,10**9)
    st['f']=max(st['f'],max(len([p for p in P if p[0]<INF]) for P in F.values()))
    return F
def gad(rng): return D5(rng.randint(3,4),rng.choice([1,2,3,5,7]),2*rng.randint(0,60))
def nest(depth,rng,kind):
    if depth==0: return gad(rng)
    nk='S' if kind=='P' else 'P'
    return Node(kind,[nest(depth-1,rng,nk),nest(depth-1,rng,nk)])
rng=random.Random(int(sys.argv[1]))
for depth in range(0,int(sys.argv[2])+1):
    best=0; mm=0
    for t in range(int(sys.argv[3])):
        tr=nest(depth,rng,rng.choice('SP')); st={'f':0}; solve(tr,st); best=max(best,st['f']); mm=m(tr)
    print(f"nesting depth {depth}: m~{mm}, max per-cost frontier {best}, frontier/m={best/mm:.2f}"); sys.stdout.flush()
