import random, sys, time
from sp_dp import combine, Node, INF
def bal(depth,rng,W,kind):
    if depth==0:
        k=rng.randint(1,2)
        return Node('E',w=rng.randint(1,W)) if k==1 else Node('S',[Node('E',w=rng.randint(1,W)),Node('E',w=rng.randint(1,W))])
    nk='S' if kind=='P' else 'P'
    return Node(kind,[bal(depth-1,rng,W,nk),bal(depth-1,rng,W,nk)])
def m(nd): return 1 if nd.kind=='E' else sum(m(k) for k in nd.kids)
def solve(nd,mode,st):
    if nd.kind=='E': return {0:[(nd.w,nd.w)],1:[(INF,-INF if mode=='MR' else nd.w)]}
    F=solve(nd.kids[0],mode,st)
    for k in nd.kids[1:]: F=combine(F,solve(k,mode,st),nd.kind,10**9)
    st['f']=max(st['f'],max(len([p for p in P if p[0]<INF]) for P in F.values()))
    st['tot']=max(st['tot'],sum(len(P) for P in F.values()))
    return F
def leaves(nd,acc):
    if nd.kind=='E': acc.append(nd)
    for k in nd.kids: leaves(k,acc)
rng=random.Random(int(sys.argv[1]))
for depth in range(3,int(sys.argv[2])+1):
    best=(0,0)
    for trial in range(int(sys.argv[3])):
        W=rng.choice([10,1000,2**30]); t=bal(depth,rng,W,rng.choice('SP'))
        st={'f':0,'tot':0}; solve(t,'MR',st); best=max(best,(st['f'],st['tot']))
    # weight annealing on the last tree
    L=[]; leaves(t,L); st={'f':0,'tot':0}; solve(t,'MR',st); cur=st['f']; t0=time.time()
    while time.time()-t0<float(sys.argv[4]):
        e=rng.choice(L); old=e.w; e.w=max(1,int(old*rng.choice([0.5,0.9,1.1,2]))+rng.randint(-3,3))
        st={'f':0,'tot':0}; solve(t,'MR',st)
        if st['f']>=cur: cur=st['f']
        else: e.w=old
    print(f"depth={depth} m~{m(t)}: max per-cost frontier random={best[0]} (total {best[1]}), after weight annealing={cur}"); sys.stdout.flush()
