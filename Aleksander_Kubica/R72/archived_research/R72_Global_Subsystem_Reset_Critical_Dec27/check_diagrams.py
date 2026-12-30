from itertools import permutations,product
from collections import Counter
from math import comb
def cycle_partition(p,r):
    l=p*r
    return tuple((i//p)*p+(i+1)%p for i in range(l))
def cyc(p):
    return tuple((i+1)%p for i in range(p))
def length(a):
    seen=set();c=0
    for i in range(len(a)):
        if i not in seen:
            c+=1
            while i not in seen:
                seen.add(i);i=a[i]
    return len(a)-c
def dist(a,b):
    inv=[0]*len(a)
    for i,x in enumerate(a):inv[x]=i
    return length(tuple(inv[x] for x in b))
def conv(a,b):
    c=Counter()
    for i,x in a.items():
        for j,y in b.items():
            c[i+j]+=x*y
    return c
def moments(p,r,q,noniso=False):
    if r==0:return Counter({0:1})
    l=p*r
    s=list(permutations(range(l))); B=cycle_partition(p,r); R=cyc(l)
    ln=[length(a) for a in s];b=[dist(B,a) for a in s];e=[dist(a,R) for a in s]
    D=[[dist(a,z) for z in s] for a in s]
    masks=[]
    for a in s:
        mask=0
        for i,j in enumerate(a):
            if i//p!=j//p: mask|=1<<(i//p);mask|=1<<(j//p)
        masks.append(mask)
    out=Counter()
    for path in product(range(len(s)),repeat=q):
        E=q*(b[path[0]]+e[path[-1]]+sum(D[a][z] for a,z in zip(path,path[1:]))-length(B)-length(R))+2*sum(ln[j] for j in path)
        assert E>=0
        mask=0
        for j in path:mask|=masks[j]
        if mask==(1<<r)-1:
            assert (q+1)*E>=r*q,(p,r,q,path,E)
            out[E]+=1
        elif not noniso:out[E]+=1
    return out
for p,r,q in [(1,4,1),(1,4,2),(1,4,3),(2,2,1),(2,2,2),(2,2,3),(2,3,1),(3,2,1)]:
    m=[moments(p,j,q) for j in range(r+1)]
    mu=m[1]; centered=Counter()
    for j in range(r+1):
        a=m[j]
        for _ in range(r-j):a=conv(a,mu)
        sign=(-1)**(r-j)*comb(r,j)
        for k,v in a.items():centered[k]+=sign*v
    centered=Counter({k:v for k,v in centered.items() if v})
    ref=moments(p,r,q,True)
    assert centered==ref,(p,r,q, centered, ref)
    print(p,r,q,'isolated block exact cancellation and deficit PASS',sum(ref.values()))
