#!/usr/bin/env python3
"""Exact weighted-strip checks; lattice adjacency/Bareiss conventions from K069 hole69.py.
No numerical quadrature or assumptions about irrationality enter these finite tests.
"""
from itertools import combinations
from fractions import Fraction
from math import prod, factorial
from functools import lru_cache

def det(mat):
    a=[r[:] for r in mat]; z=1; sign=1
    for i in range(len(a)-1):
        if not a[i][i]:
            j=next((j for j in range(i+1,len(a)) if a[j][i]),None)
            if j is None: return 0
            a[i],a[j]=a[j],a[i]; sign=-sign
        pivot=a[i][i]
        for j in range(i+1,len(a)):
            t=a[j][i]
            if not t and z==pivot: continue
            for k in range(i+1,len(a)):
                a[j][k],r=divmod(pivot*a[j][k]-t*a[i][k],z)
                assert r==0
        z=pivot
    return sign*a[-1][-1] if a else 1

def matrix(m,n,w,mode):
    A,B=2*m-n,2*m+n
    def inside(x,y): return max(x,y)<=A and min(x,y)>=-B and abs(x-y)<=B
    edges={}
    for x in range(-B,A):
        for y in range(-B,A):
            if -m-n<=x<-n and -n<=y<m-n: continue
            for col,(u,v) in enumerate(((x+1,y),(x,y+1))):
                p=[(x,y),(x+1,y+1),(u,v)]
                if all(inside(*q) for q in p):
                    for e in combinations(sorted(p),2): edges.setdefault(e,[]).append((col,(x,y)))
    sides=[sorted({q for l in edges.values() for j,q in l if j==i}) for i in (0,1)]
    ii,jj=({p:i for i,p in enumerate(s)} for s in sides)
    mat=[[0]*len(jj) for _ in ii]; weighted=0
    for l in edges.values():
        if len(l)!=2: continue
        (b,p),(ww,q)=sorted(l); assert b==0 and ww==1
        x,y=p; d=y-x
        is_strip=p==q and -B<=x<-m-n and m<=d<2*m
        is_cut=p==q and -B<=x<-m-n and d==m
        if mode=='strip': value=w if is_strip else 1; weighted+=is_strip
        else: value=w**m if is_cut else 1; weighted+=is_cut
        mat[ii[p]][jj[q]]=value
    assert weighted==(m*m if mode=='strip' else m),(m,n,mode,weighted)
    return mat

@lru_cache(None)
def D(m): return prod(factorial(j) for j in range(m))
def rise(x,m): return prod(range(x,x+m))

def sector(m,n,w):
    P=Fraction(D(m)**6*D(5*m)*D(3*m)**3,D(4*m)**2*D(2*m)**4*D(m+n)*D(3*m+n))
    sites=[*range(1,m+1),*range(2*m+1,3*m+1)]
    value=P*sum(prod((b-a)**2 for a,b in combinations(X,2))*prod(rise(x,m)*rise(3*m+1-x,m)*rise(m+1-x,m)**2*(w**m if x<=m else 1) for x in X) for X in combinations(sites,n))
    assert value.denominator==1
    return value.numerator

if __name__=='__main__':
    count=0
    for m in range(1,5):
        for n in range(1,m+1):
            for w in (2,3):
                a=abs(det(matrix(m,n,w,'strip')))
                b=abs(det(matrix(m,n,w,'cut')))
                c=sector(m,n,w)
                assert a==b==c,(m,n,w,a,b,c)
                count+=1
                print(f'm={m} n={n} w={w}: exact strip = cut = section PASS',flush=True)
    print(f'All {count} exact weighted polygon comparisons PASS')
