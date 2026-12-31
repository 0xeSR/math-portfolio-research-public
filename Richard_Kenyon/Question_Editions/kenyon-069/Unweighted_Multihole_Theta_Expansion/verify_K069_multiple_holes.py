#!/usr/bin/env python3
"""Exact finite comparison of unweighted multi-rhombic-hole polygon determinants and sector sums."""
from verify_K069_weighted_strip import det,D
from itertools import combinations
from math import prod
from fractions import Fraction

def adjacency(m,n,blocks):
    A,B=2*m-n,2*m+n; r=m+n
    def inside(x,y):return max(x,y)<=A and min(x,y)>=-B and abs(x-y)<=B
    edges={}
    for x in range(-B,A):
        for y in range(-B,A):
            if any(a-B<=x<b-B and a-r<=y<b-r for a,b in blocks):continue
            for col,(u,v) in enumerate(((x+1,y),(x,y+1))):
                p=[(x,y),(x+1,y+1),(u,v)]
                if all(inside(*q) for q in p):
                    for e in combinations(sorted(p),2):edges.setdefault(e,[]).append((col,(x,y)))
    sides=[sorted({q for l in edges.values() for j,q in l if j==i}) for i in (0,1)]
    ii,jj=({p:i for i,p in enumerate(s)} for s in sides)
    assert len(ii)==len(jj)
    mat=[[0]*len(jj) for _ in ii]
    for l in edges.values():
        if len(l)==2:
            (b,p),(w,q)=sorted(l);assert b==0 and w==1
            mat[ii[p]][jj[q]]=1
    return abs(det(mat))

def V(S):return prod(b-a for a,b in combinations(sorted(S),2))
def section(m,n,blocks):
    H=[j for a,b in blocks for j in range(a+1,b+1)]
    assert len(H)==m and len(set(H))==m
    U=list(range(1-m,1));Vv=list(range(3*m+1,4*m+1));S=sorted(set(range(1,3*m+1))-set(H))
    # Direct product of the two exact trapezoid Vandermondes, independent of simplifying prefactors.
    count=sum(Fraction(V(H+list(X))*V(U+H+list(X)+Vv),D(m+n)*D(3*m+n)) for X in combinations(S,n))
    assert count.denominator==1
    return count.numerator

if __name__=='__main__':
    for m,blocks in [(4,[(2,3),(5,7),(9,10)]),(4,[(1,2),(5,7),(10,11)]),(5,[(2,3),(6,9),(12,13)])]:
        for n in (1,2):
            a=adjacency(m,n,blocks);b=section(m,n,blocks)
            assert a==b,(m,n,blocks,a,b)
            print(m,n,blocks,a,'exact polygon = sector PASS',flush=True)
    print('All 6 exact multihole polygon comparisons PASS')
