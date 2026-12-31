"""Exact rational test for two integration-by-parts BFR coefficient reductions.
Checks noncritical as well as critical probabilities, sparse face weights and gcd periods."""
from fractions import Fraction as Q
from collections import defaultdict
from math import gcd
import random

def power(weights, N):
    result=[{(0,0):Q(1)}]
    for n in range(N):
        d=defaultdict(Q)
        for (a,b),v in result[-1].items():
            for (i,j),q in weights.items():
                d[(a+i,b+j)] += v*q
        result.append(dict(d))
    return result

def killed(weights, N, b):
    result=[{(0,b):Q(1)}]
    for n in range(N):
        d=defaultdict(Q)
        for (a,b),v in result[-1].items():
            for (i,j),q in weights.items():
                if a+i>=0 and b+j>=0:
                    d[(a+i,b+j)] += v*q
        result.append(dict(d))
    return result

def formula(free, p, n,b,c):
    val=Q(0)
    for j in range(b+1):
        k=c+b-j+2
        l=j+1
        val += l*k*(free[n+2].get((-k,-l-1),0)-free[n+2].get((-k-1,-l),0))
    return val/(p*p*(n+1)*(n+2))

def check_case(qr, seed, maxn=9):
    p=1-sum((r+1)*val for r,val in qr.items())
    assert p>0
    weights={(1,-1):p}
    weights.update({(-i,r-i):v for r,v in qr.items() for i in range(r+1)})
    free=power({(-i,j):q for (i,j),q in weights.items()},maxn+2)
    count=0
    for b in range(5):
        ks=killed(weights,maxn,b)
        for n in range(maxn+1):
            for c in range(6):
                actual=ks[n].get((c,0),0)
                calc=formula(free,p,n,b,c)
                assert actual==calc, (seed,n,b,c,actual,calc)
                count+=1
    return count

cases=[
 {1:Q(1,3)},           # centered triangular period
 {2:Q(1,6)},           # centered quadrilateral
 {0:Q(1,9),1:Q(1,9),3:Q(1,18)},
 {3:Q(1,10)},          # centered pentagonal
 {1:Q(1,9),4:Q(1,12)},
 {0:Q(1,4),2:Q(1,20)},
 {1:Q(1,17),7:Q(1,21)},
]
rng=random.Random(20261231)
for _ in range(16):
    widths=rng.sample(range(0,8),rng.randint(1,4))
    vals={i:rng.randint(1,7) for i in widths}
    den=2*sum((r+1)*n for r,n in vals.items())+rng.randint(1,13)
    cases.append({r:Q(n,den) for r,n in vals.items()})
total=sum(check_case(c,i) for i,c in enumerate(cases))
for b in range(101):
    for c in range(101):
        got=sum(Q((j+1)*(c+b-j+2)*(c+b-2*j+1),2) for j in range(b+1))
        want=Q((b+1)*(b+2)*(c+1)*(c+2),4)
        assert got==want,(b,c,got,want)
print("Exact rational DP/CT cases:",len(cases),"; boundary-length states:",total)
print("Exact polynomial sum identity:",101*101,"pairs")
