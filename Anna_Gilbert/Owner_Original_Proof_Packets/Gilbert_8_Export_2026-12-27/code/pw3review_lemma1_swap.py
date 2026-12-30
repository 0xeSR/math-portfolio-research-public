"""Lemma 1 gap check: can one upper cap make a D trace switch a->b and an S (=-R) trace switch b->a at once?"""
import random, sys, networkx as nx
import path_three as P
from math import inf
def normalized(D,R):
    ok=all(D[i]<=D[j]+D[k] for i,j,k in ((0,1,2),(1,0,2),(2,0,1)))
    ok&=all(R[i]>=R[j]-D[k] for i in range(3) for j in range(3) for k in range(3) if len({i,j,k})==3)
    return ok and all(0<=R[i]<=D[i] for i in range(3))
D,R=(10,16,10),(2,12,2)
print('example profile normalized:',normalized(D,R))
print('after upper cap 5 on pair 2:',P.update((D,R),('upper',2,5)),' (D_1: 16->15 from D_0+5, R_0: 2->7 from R_1-5)')
# instrument the solver: count strict mixed swaps on retained profiles
swaps=[0]; total=[0]; ex=[None]
orig=P.update
def upd(profile,action):
    out=orig(profile,action)
    if out is not None and action[0]=='upper':
        (D,R),(d,r)=profile,out; c=action[1]; w=action[2]; a,b=(c+1)%3,(c+2)%3
        total[0]+=1
        for x,y in ((a,b),(b,a)):
            if D[x]<inf and D[x]+w<D[y] and d[y]==D[x]+w and R[y]-w>R[x] and r[x]==R[y]-w and r[x]>0:
                swaps[0]+=1
                if ex[0] is None: ex[0]=(profile,action,out)
    return out
P.update=upd
from pw3review_review_pw3 import rand_pw3
rng=random.Random(int(sys.argv[1]))
for t in range(int(sys.argv[2])):
    G,bags=rand_pw3(rng,rng.randint(4,14),rng.choice([20,1000,10**6]),rng.choice([.6,.9]))
    if G.number_of_edges()<3: continue
    for io in (False,True): P.solve_graph(G,bags,io)
print(f"upper-cap updates on retained profiles: {total[0]}; strict simultaneous mixed swaps: {swaps[0]}")
print('first example (profile, action, result):',ex[0])
