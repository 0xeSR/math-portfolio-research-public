# For each parallel node X = A || B: for each child coordinate value v (an r or d value supplied by a child
# to a mixed output whose R is new at X), count the distinct output costs at which v produces a new R.
import random, sys
from sp_dp import combine, Node, INF, random_sp
from sp_anneal import mutate
from profile_tools import full
from profile_tools import D5
def VR(F): return {d+r for P in F.values() for d,r in P if d<INF}
best=[0,None]
def solve(nd):
    if nd.kind=='E': return {0:[(nd.w,nd.w)],1:[(INF,-INF)]}
    F=solve(nd.kids[0])
    for k in nd.kids[1:]:
        G2=solve(k); H=combine(F,G2,nd.kind,10**9)
        if nd.kind=='P':
            old=VR(F)|VR(G2); raw=full(F,G2,'P'); use={}
            for c,P in H.items():
                Ps=set(P)
                for (d,r,d1,d2,c1,c2) in raw.get(c,[]):
                    if (d,r) not in Ps or d==INF or d+r in old: continue
                    # mixed: d from one side, r from the other
                    if d==d1 and r!=max(r,-INF) : pass
                    src=('r',r) ; use.setdefault(src,set()).add(c)
                    use.setdefault(('d',d),set()).add(c)
            for v,cs in use.items():
                if len(cs)>best[0]: best[0]=len(cs); best[1]=(v,sorted(cs))
        F=H
    return F
rng=random.Random(int(sys.argv[1])); n=0
while n<int(sys.argv[2]):
    r=random_sp(rng.randint(6,40),rng,rng.choice([6,20,1000,2**30]))
    if r is None: continue
    solve(r[0]); n+=1
print('random: max number of output costs at which one child value yields a new R:',best)
t=Node('P',[D5(4,1,10),D5(4,3,40)]); solve(t); print('rich parallel node:',best)
cur=0; t=Node('P',[Node('E',w=5),Node('S',[Node('E',w=3),Node('E',w=4)])])
for s in range(1500):
    t2=mutate(t,rng,36); b0=best[0]; best[0]=0; solve(t2)
    if best[0]>=cur: t,cur=t2,best[0]
    best[0]=max(b0,best[0])
print('after annealing:',best)
