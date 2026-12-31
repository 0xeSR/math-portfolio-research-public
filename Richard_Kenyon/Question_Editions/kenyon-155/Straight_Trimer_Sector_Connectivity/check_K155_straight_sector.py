"""Independent finite checks of straight-trimer sector connectivity and physical layering."""
from itertools import product
from random import Random

def reduction(w):
    alive=list(range(len(w))); deleted={}
    while True:
        for j in range(len(alive)-2):
            i,h,k=alive[j:j+3]
            if w[i]==w[h]==w[k]:
                deleted[i]=(i,h,k); del alive[j:j+3]; break
        else: return tuple(w[i] for i in alive),alive,deleted

def parallel(*seqs):
    return [sum((s[i] if i<len(s) else [] for s in seqs),[]) for i in range(max(map(len,seqs),default=0))]

def canonical(w):
    reduced,surv,triples=reduction(w)
    def flatten(lo,hi,letter):
        if lo>=hi:return []
        i,j,k=triples[lo]
        assert i==lo and k<hi
        x=w[i]
        r=parallel(flatten(i+1,j,x),flatten(j+1,k,x))
        r.append([(z,letter) for z in range(i,k+1,3)])
        return parallel(r,flatten(k+1,hi,letter))
    cuts=[-1]+surv+[len(w)]
    rounds=parallel(*(flatten(a+1,b,0) for a,b in zip(cuts,cuts[1:])))
    tokens=[]
    for a,b in zip(cuts,cuts[1:]):
        tokens.extend([('T',0)]*((b-a-1)//3))
        if b<len(w):tokens.append(('S',w[b]))
    swaps=0
    while True:
        edits1=[];edits2=[];new=[];j=0;pos=0
        while j<len(tokens):
            if j+1<len(tokens) and tokens[j][0]=='T' and tokens[j+1][0]=='S':
                x=tokens[j+1][1];edits1.append((pos,x));edits2.append((pos+1,0))
                new.extend(reversed(tokens[j:j+2]));j+=2;pos+=4
            else:
                new.append(tokens[j]);pos+=1 if tokens[j][0]=='S' else 3;j+=1
        if not edits1:break
        swaps+=1;rounds.extend([edits1,edits2]);tokens=new
    assert swaps<=len(tokens)
    z=list(w);inverse=[]
    for rd in rounds:
        used=set();rev=[]
        for j,x in rd:
            assert len(set(z[j:j+3]))==1 and len(z[j:j+3])==3
            cells=set(range(j,j+3));assert not (cells&used);used|=cells
            rev.append((j,z[j]));z[j:j+3]=[x]*3
        inverse.append(rev)
    assert tuple(z)==reduced+(0,)*(len(w)-len(reduced))
    assert len(rounds)<=len(w)/3+2*len(w)
    return tuple(z),rounds,inverse[::-1]

def physical(w,z,rounds):
    h=list(w); B=0; occupied=set()
    def place(cells):
        cells=set(cells);assert len(cells)==3 and not cells&occupied
        occupied.update(cells)
    for rd in rounds:
        used=set()
        for i,x in rd:
            assert len(set(h[i:i+3]))==1
            assert not used.intersection(range(i,i+3));used.update(range(i,i+3))
            for _ in range((x-h[i])%3):
                place((j,h[j]) for j in range(i,i+3))
                for j in range(i,i+3):h[j]+=1
        B+=6
        for j in range(len(h)):
            goal=B+h[j]%3
            assert h[j]<=goal and (goal-h[j])%3==0
            for y in range(h[j],goal,3):place((j,k) for k in range(y,y+3))
            h[j]=goal
    assert h==[B+x for x in z]
    assert occupied=={(j,y) for j in range(len(w)) for y in range(w[j],h[j])}
    assert B<=28*len(w)

count=0
for m in range(10):
    for w in product(range(3),repeat=m):
        canonical(w);count+=1
print('PASS exhaustive canonical word algorithms:',count,'words through length 9')
rng=Random(2026)
for _ in range(500):
    m=rng.randrange(1,50); w=tuple(rng.randrange(3) for _ in range(m))
    c,a,_=canonical(w)
    z=list(w)
    for _ in range(100):
        j=rng.randrange(max(1,m-2))
        if len(z[j:j+3])==3 and len(set(z[j:j+3]))==1:z[j:j+3]=[rng.randrange(3)]*3
    z=tuple(z);c2,_,b=canonical(z)
    assert c==c2
    physical(w,z,a+b)
print('PASS 500 random compatible pairs, full physical placement coverage')
