"""Structural adversarial search on chains with 3-vertex interfaces: mutate pieces (new vertices, edges,
next interface) and weights to maximise the retained frontier per cost of the exact DP in chain3.py."""
import random, sys, time, copy
from chain3 import run
def build(spec):
    """spec: list of pieces; piece = (nnew, edges as index pairs into old_if+new, weights, next_if indices)."""
    pieces=[]; ifs=[(0,1,2)]; nxt=3; seen=set()
    for nnew,eds,ws,nif in spec:
        I=ifs[-1]; new=list(range(nxt,nxt+nnew)); nxt+=nnew; V=list(I)+new; es=[]
        for (i,j),w in zip(eds,ws):
            a,b=V[i],V[j]; key=frozenset((a,b))
            if a==b or key in seen: continue
            seen.add(key); es.append((a,b,w))
        pieces.append(es); ifs.append(tuple(V[k] for k in nif))
    return pieces,ifs
def rand_piece(rng,W):
    nnew=rng.choice([1,1,2]); V=3+nnew
    pairs=[(i,j) for i in range(V) for j in range(i+1,V) if j>=3]   # every edge touches a new vertex
    eds=rng.sample(pairs,rng.randint(nnew,min(len(pairs),nnew+3)))
    ws=[rng.randint(1,W) for _ in eds]
    keep=rng.sample(range(3),3-min(nnew,2)) if True else []
    nif=sorted(rng.sample(range(3),3-nnew))+list(range(3,3+nnew)) if nnew<3 else [3,4,5]
    return (nnew,eds,ws,nif[-3:])
def score(spec):
    pieces,ifs=build(spec)
    if any(len(set(f))<3 for f in ifs): return -1,0
    st=[]
    try: run(pieces,ifs,False,st)
    except ValueError: return -1,0
    m=sum(len(p) for p in pieces); return max(st),m
def mutate(spec,rng):
    s=copy.deepcopy(spec); r=rng.random(); W=rng.choice([20,1000,10**6])
    if r<0.25 and len(s)<int(sys.argv[3]): s.insert(rng.randrange(len(s)+1),rand_piece(rng,W))
    elif r<0.35 and len(s)>2: s.pop(rng.randrange(len(s)))
    elif r<0.55: s[rng.randrange(len(s))]=rand_piece(rng,W)
    else:
        t=rng.randrange(len(s)); nnew,eds,ws,nif=s[t]
        if ws:
            j=rng.randrange(len(ws)); ws=list(ws); ws[j]=max(1,ws[j]+rng.choice([-1,1])*rng.choice([1,5,50,500,5000])); s[t]=(nnew,eds,ws,nif)
    return s
rng=random.Random(int(sys.argv[1])); best=(-1,0,None); t0=time.time()
spec=[rand_piece(rng,100) for _ in range(6)]; cur=score(spec)
while time.time()-t0<float(sys.argv[2]):
    s2=mutate(spec,rng); sc=score(s2)
    if sc[0]<0: continue
    if sc[0]>=cur[0] or rng.random()<0.03: spec,cur=s2,sc
    if sc[0]>best[0]: best=(sc[0],sc[1],s2); print(f"t={time.time()-t0:.0f}s new best: max frontier per cost {sc[0]} with m={sc[1]} edges, {len(s2)} pieces"); sys.stdout.flush()
print('final best',best[:2])
