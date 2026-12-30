"""Enumerate disjoint continuations of two attaining traces after one real
path_three.update. Include all ties except a distance reborn at a cap.
No trace may acquire a new mark in the tested interval.
"""
from collections import Counter
from itertools import product, permutations
from math import inf
from path_three import update

directions=list(permutations(range(3)))
def normalized(d,r):
    return all(x<=y for x,y in zip(r,d)) and all(
        d[i]<=d[j]+d[k] and r[i]<=r[j]+d[k] for i,j,k in directions)

def choices(P,Q,op,sign,i):
    kind,c,w=op
    z=P[sign][i]
    if (not sign and z==inf) or (sign and z==0):
        return []
    delta=0
    other=None
    if kind=='upper':
        if c==i and not sign and Q[0][i]==w:
            return []  # the latest-birth rule
        if c!=i:
            other=3-c-i
    if c!=i and kind in ('drop','loose'):
        return []
    if c!=i and kind=='keep':
        delta=w
    slope=-1 if sign else 1
    return [j for j,a in ((i,delta),(other,w)) if j is not None and
            Q[sign][j]==z+slope*a and (not sign or Q[sign][j]>0)]

def closed(P,s,t,x,y):
    d,r=P
    z=3-x-y
    if s==t==0:
        return True
    if s==t==1:
        return r[x]+r[y]<=r[z]
    return d[x]>=d[z]+r[y] and d[x]+r[x]>=d[y]+r[y]

def check(P,action,counts):
    Q=update(P,action)
    if Q is None:
        return
    assert normalized(*Q),(P,action,Q)
    counts['valid updates']+=1
    options=[[choices(P,Q,action,s,x) for x in range(3)] for s in range(2)]
    for s,t in ((0,0),(0,1),(1,1)):
        for x,y,_ in directions:
            for u,v in product(options[s][x],options[t][y]):
                if u==v:
                    continue
                n=int(x!=u)+int(y!=v)
                before=closed(P,s,t,x,y)
                after=closed(Q,s,t,u,v)
                witness=(P,action,Q,(s,t),(x,y),(u,v))
                assert not before or (not n and after),witness
                assert not n or after,witness
                assert n<2 or s!=t,witness
                counts[('DD','DR','RR')[s+t]+' '+('stay','single','swap')[n]]+=1

if __name__=='__main__':
    counts=Counter()
    example=((10,16,10),(2,12,2))
    op=('upper',2,5)
    assert normalized(*example)
    assert update(example,op)==((10,15,5),(7,12,2))
    sample=Counter()
    check(example,op,sample)
    assert sample['DR swap']==1
    print("Original strict mixed swap reproduced.",flush=True)
    ops=[(o,c,w) for o in ('upper','lower','keep','loose','drop')
         for c in range(3) for w in ([0] if o=='drop' else range(1,5))]
    for D in product([1,2,3,4,inf],repeat=3):
        for R in product(range(5),repeat=3):
            if not normalized(D,R):
                continue
            counts['input profiles']+=1
            for op in ops:
                check((D,R),op,counts)
    assert counts['DR swap']>0
    for key,num in sorted(counts.items()):
        print(key,num)
    print('No violations of the one-switch-time invariant.')
