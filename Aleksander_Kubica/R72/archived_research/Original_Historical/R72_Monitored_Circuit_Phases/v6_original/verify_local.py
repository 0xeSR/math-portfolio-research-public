#!/usr/bin/env python3
"""Exact finite checks supporting Sections 3 and 6.

No floating point arithmetic, solver, circuit simulation or asymptotic claim.
Enumerate external equivalence relations on four corners plus wired A,B.
A/B alternating outside connectivity is excluded by the planar lemma in
the manuscript. Remaining relations form a superset of planar relations.
Boundary cells allow a subset of their sides to be available to crossings.
"""
from fractions import Fraction
from itertools import product

def partitions(n):
    def rec(x):
        if len(x)==n:
            yield tuple(x); return
        for a in range(max(x)+2):
            yield from rec(x+[a])
    yield from rec([0])

sides=[(0,1),(1,2),(2,3),(3,0)]
# Sides 0,1 input; 2,3 output (adjacent in cyclic order).
partners=lambda e: (2,3) if e<2 else (0,1)

def conn(part,mask):
    p=list(range(6))
    def find(x):
        while p[x]!=x:
            p[x]=p[p[x]]; x=p[x]
        return x
    def union(a,b):
        p[find(a)]=find(b)
    for i in range(6):
        for j in range(i):
            if part[i]==part[j]: union(i,j)
    for e,(a,b) in enumerate(sides):
        if (mask>>e)&1: union(a,b)
    return find(4)==find(5)

def alternating(part):
    A,B=part[4],part[5]
    return tuple(part[:4]) in ((A,B,A,B),(B,A,B,A))

cases=pivotal=excluded=0
for part in partitions(6):
    if part[4]==part[5]: continue
    if alternating(part):
        excluded+=1; continue
    for available in range(16):
        if not conn(part,available): continue
        cases+=1
        witnessed=False
        for mask in range(16):
            if conn(part,mask&available): continue
            for e in range(4):
                if mask>>e&1 or not conn(part,(mask|1<<e)&available):
                    continue
                pivotal+=1
                possible=False
                for f in partners(e):
                    m=mask|1<<f
                    if not conn(part,m&available) and conn(part,(m|1<<e)&available):
                        possible=witnessed=True
                assert possible,(part,available,mask,e)
        assert witnessed
print("Pivotal surgery PASS:",cases,"nonconstant external cases;",pivotal,"pivotal mask/edge cases;",excluded,"alternating relations excluded by planar lemma.")
# Uniformity of the exact one-target upper coupling.
for q in (Fraction(1,7),Fraction(2,5),Fraction(4,7),Fraction(1,100)):
    s=1-(1-q)**4
    active=[Fraction(0)]*4; inactive=[Fraction(0)]*4
    for flags in product((0,1), repeat=4):
        k=sum(flags); mass=q**k*(1-q)**(4-k)
        if k:
            for e,flag in enumerate(flags):
                if flag: active[e]+=mass/k
        else:
            for e in range(4): inactive[e]+=mass/4
    assert active==[s/4]*4 and inactive==[(1-s)/4]*4
    # Every reopened target selected on active is a success flag by construction.
    assert q>=s/4
print("Exact marker law PASS: four rational reopen probabilities, uniform targets and activity, no floating point.")
# Resource P0 is even in every port-cell subset.
terms=0
for part in partitions(4):
    groups=sorted(set(part))
    for signs in product((0,1), repeat=4):
        if sum(signs)%2: continue # full pure double resource swap-even
        parity=[sum(signs[i] for i in range(4) if part[i]==g)%2 for g in groups]
        inactive=all(x==0 for x in parity)
        # P0 = average of all subset swaps of cell groups
        average=Fraction(sum((-1)**sum(parity[j] for j,b in enumerate(bits) if b)
                        for bits in product((0,1),repeat=len(groups))),2**len(groups))
        assert average==int(inactive)
        assert sum(parity)%2==0
        terms+=1
print("Resource cell-parity projector PASS:",terms,"even sign/group terms.")

