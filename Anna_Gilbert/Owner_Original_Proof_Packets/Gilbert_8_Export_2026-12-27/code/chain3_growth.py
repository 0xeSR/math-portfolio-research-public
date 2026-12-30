import random, sys, time
from chain3 import run, k4chain
rng=random.Random(int(sys.argv[1]))
for L in (5,10,20,40):
    best=0
    for trial in range(int(sys.argv[2])):
        pieces,ifs=k4chain(L,rng,rng.choice([20,1000,2**30]),p_drop=rng.choice([0,.3]),p_sub=rng.choice([0,.3]))
        st=[]; run(pieces,ifs,False,st); best=max(best,max(st))
    # weight annealing on one chain
    pieces,ifs=k4chain(L,rng,1000,p_drop=.2,p_sub=.2); st=[]; run(pieces,ifs,False,st); cur=max(st); t0=time.time()
    while time.time()-t0<float(sys.argv[3]):
        t=rng.randrange(len(pieces)); j=rng.randrange(len(pieces[t])); a,b,w=pieces[t][j]
        pieces[t][j]=(a,b,max(1,w+rng.choice([-1,1])*rng.choice([1,10,100,500])))
        st=[]; run(pieces,ifs,False,st)
        if max(st)>=cur: cur=max(st)
        else: pieces[t][j]=(a,b,w)
    m=sum(len(p) for p in pieces)
    print(f"chain length {L} (m~{m}): max per-cost frontier random={best}, after weight annealing={cur}"); sys.stdout.flush()
