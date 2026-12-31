from fractions import Fraction as F
from itertools import product, combinations
from functools import lru_cache
from math import comb
import mpmath as mp
from collections import defaultdict
mp.mp.dps=50
def add(a,b):return [x+y for x,y in zip(a,b)]+a[len(b):]+b[len(a):]
def mul(a,b):
    out=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out
def pol(n, edges):
    @lru_cache(None)
    def p(mask):
        if not mask:return [F(1)]
        u=(mask&-mask).bit_length()-1; m=mask^(1<<u); o=p(m)
        for v,w in edges[u]:
            if m&(1<<v):o=add(o,[F(0)]+[w*z for z in p(m^(1<<v))])
        return o
    return p
def graph(n, pairs):
    edges=[[] for _ in range(2*n)]
    for i,j,w in pairs:
        edges[i].append((n+j,w)); edges[n+j].append((i,w))
    return edges
count=0
for g in range(512):
    edges=graph(3,[(i,j,F(1+i*3+j,2+i+j)) for i,j in product(range(3),repeat=2) if g&(1<<(3*i+j))])
    p=pol(3,edges); M=(1<<6)-1
    for i,j in product(range(3),repeat=2):
        a=mul(p(M),p(M^(1<<i)^(1<<(3+j))))
        b=mul(p(M^(1<<i)),p(M^(1<<(3+j))))
        a=a+[0]*(max(0,len(b)-len(a)));b=b+[0]*(max(0,len(a)-len(b)))
        assert all(x>=y for x,y in zip(a,b))
        count+=1
print('weighted correlation coefficient checks',count)
num_moment=num_tail=0
for n in range(2,6):
    for shifts in range(1,1<<n):
        ss=[s for s in range(n) if (shifts>>s)&1]
        if len(ss)>3:continue
        weights={s:F(1+s,2+s) for s in ss}
        edges=graph(n,[(i,(i+s)%n,w) for i in range(n) for s,w in weights.items()])
        q=pol(n,edges)((1<<(2*n))-1)
        assert len(q)==n+1 and q[n]>0
        # q coefficients elementary symmetric of gamma, Newton recurrence.
        s=[F(n)]+[F(0)]*12
        for k in range(1,13):
            s[k]=sum((-1)**(i-1)*q[i]*s[k-i] for i in range(1,min(k-1,n)+1))+( (-1)**(k-1)*k*q[k] if k<=n else 0 )
        # Exact path-tree weighted adjacency closed walks with sqrt weights avoided:
        # count walks on rooted tree via DP on current simple path and factorial-free factor
        # w on each down-traversal, 1 on each up-traversal.
        d={(0,):F(1)}
        for j in range(1,25):
            out=defaultdict(F)
            for path,c in d.items():
                if len(path)>1:out[path[:-1]]+=c
                for v,w in edges[path[-1]]:
                    if v not in path:out[path+(v,)]+=c*w
            d=out
            if j%2==0:
                assert d.get((0,),0)==s[j//2]/n
                num_moment+=1
        A=len(ss)**2*max(weights.values())
        D=sum(weights.values())
        def m(x):return mp.mpf(x.numerator)/x.denominator
        h=mp.log(m(q[n]))/(2*n)
        S=mp.log(m(A))/2
        for k in range(1,13):
            a=sum(F(comb(k,j)*(-1)**j)*s[j]/n/A**j for j in range(k+1))
            assert 0<=a<=1
            assert m(a)<=mp.sqrt(mp.pi*m(A)/m(D)/k)
            S-=m(a)/(2*k)
            assert S-h>=-mp.mpf('1e-45')
            assert S-h<=mp.sqrt(mp.pi*m(A)/m(D)/k)
            num_tail+=1
print('exact path-tree/Newton moment checks',num_moment)
print('high precision tail checks',num_tail)
