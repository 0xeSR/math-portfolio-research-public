#!/usr/bin/env python3
"""Exact finite structural checks for varying-width profile sectors."""
from itertools import product, permutations
from itertools import accumulate
from fractions import Fraction as F
from math import prod
from random import Random

def count(w):
    L=sum(w)//2; q=len(w); a=[0]+list(accumulate(w)); total=0
    for i in product(*(range(x+1) for x in w)):
        if sum(i)!=L:continue
        I=[0]+list(accumulate(i))
        def h(k,prev):
            if k==q:return 1
            return sum(h(k+1,v) for v in range(max(prev,I[k+1]),min(L,a[k]-I[k])+1))
        total+=h(0,0)
    return total

checks=0
for w in product(range(1,9),repeat=3):
    if sum(w)%2:continue
    L=sum(w)//2
    if max(w)>L:continue
    assert count(w)==L-w[1]+1,(w,count(w),L-w[1]+1)
    checks+=1
print(f'{checks} q=3 varying-width sectors, exact count L−w_middle+1 PASS')

rng=Random(147);checks=0
for q in range(3,9):
    for _ in range(500):
        w=[rng.randint(1,20) for j in range(q)]
        if 2*max(w)>=sum(w):continue
        p=[F(x*2,sum(w)) for x in w];a=[F(0)]+list(accumulate(p))
        greedy=[max(F(0),a[r+1]-1)-max(F(0),a[r]-1) for r in range(q)]
        fac=(1-p[-1])/(2-p[0]-p[-1]); prop=[F(0)]+[fac*x for x in p[1:-1]]+[p[-1]]
        assert sum(greedy)==sum(prop)==1 and 0<fac<1
        e=F(1,2)
        while True:
            u=[(1-e)*x+e*y for x,y in zip(greedy,prop)]; U=[F(0)]+list(accumulate(u))
            if all(U[r+1]<a[r]-U[r] for r in range(1,q-1)):break
            e/=2;assert e>F(1,10**8)
        h=[F(0)]+[(U[r+1]+a[r]-U[r])/2 for r in range(1,q-1)]+[F(1)]
        assert all(0<u[r]<p[r] for r in range(1,q-1)) and sum(u)==1
        assert all(h[r]<h[r+1] for r in range(q-1))
        assert all(U[r+1]<h[r]<a[r]-U[r] for r in range(1,q-1))
        checks+=1
print(f'{checks} varying-width orders q=3..8, rational strict interior witnesses PASS')

def multiplicities(K):
    target=sum(K);out=[]
    def rec(q,left,acc):
        if q==len(K):
            if left==0:out.append(tuple(acc))
        else:
            for v in range(left//K[q]+1):rec(q+1,left-v*K[q],acc+[v])
    rec(0,target,[]);return out
for profile in [(F(2,5),F(7,10),F(9,10)),(F(1,2),)*4,(F(1,10),F(1,5),F(4,5),F(9,10))]:
    for scale in (100,500,2000,10000):
        base=[int(scale*x)//2*2 for x in profile];radius=int(scale**.5)//2
        # Search randomized even points in the target boxes; existence proof independent of this test.
        for _ in range(20000):
            K=[b+2*rng.randint(-radius,radius) for b in base]
            if min(K)<=2 or max(K)>sum(K)//2-len(K)+2:continue
            if multiplicities(K)==[(1,)*len(K)]:break
        else:continue
        break
    else:raise AssertionError(profile)
    print('profile',profile,'unique even multiplicity example',K)
