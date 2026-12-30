# independent brute force: ALL ways to give each of 3 thieves 3 red and 3 blue beads (1680*1680), no shortcuts
from itertools import permutations
from collections import Counter
v=[0,0,0,2,7,2,2,5,5, 5,5,2,2,7,2,0,0,0]
R=v[:9]; B=v[9:]
own=sorted(set(permutations((0,0,0,1,1,1,2,2,2))))
assert len(own)==1680
cuts=lambda o: sum(o[i]!=o[i+1] for i in range(len(o)-1))
def info(vals,o):
    s=[0]*3; m=[0]*3
    for x,j in zip(vals,o): s[j]+=x; m[j]=max(m[j],x)
    return o[0],o[-1],cuts(o),tuple(s),tuple(m)
IR=[info(R,o) for o in own]; IB=[info(B,o) for o in own]
allc=Counter(); ef=Counter(); ex={}
for a,(f,l,c,s,m) in zip(own,IR):
    for b,(f2,l2,c2,s2,m2) in zip(own,IB):
        k=c+c2+(l!=f2); 
        if k>8: continue
        allc[k]+=1
        S=[s[j]+s2[j] for j in range(3)]; M=[max(m[j],m2[j]) for j in range(3)]
        if max(S[j]-M[j] for j in range(3))<=min(S): ef[k]+=1; ex.setdefault(k,(a+b,S,M))
print('fair splittings by number of cuts',sorted(allc.items())); print('of these EF1',sorted(ef.items()))
for k in sorted(ex): print(k,ex[k])
