#!/usr/bin/env python3
from collections import defaultdict, Counter
from itertools import product

def check(steps,m,n):
    X=[0]; Y=[m]
    for dx,dy in steps: X.append(X[-1]+dx); Y.append(Y[-1]+dy)
    N=len(steps)
    assert (X[-1],Y[-1])==(n,0) and min(X+Y)>=0
    source=-1; sink=N
    out=defaultdict(list); inc=defaultdict(list)
    for t in range(N+1):
        b=next((s for s in range(t-1,-1,-1) if X[s]<X[t]),source)
        a=next((s for s in range(t,N) if Y[s+1]<Y[t]),sink)
        assert b<a
        assert b==source or steps[b]==(1,-1)
        assert a==sink or steps[a]==(1,-1)
        out[b].append(2*t)
        inc[a].append(2*t+1)
    vertices=set(out)|set(inc)
    rho={}
    for v in vertices:
        ds=out[v]+inc[v][::-1]
        for i,e in enumerate(ds): rho[e]=ds[(i+1)%len(ds)]
    darts=set(rho)
    faces=[]
    while darts:
        x=next(iter(darts)); y=x; k=0
        while True:
            darts.remove(y); k+=1; y=rho[y^1]
            if y==x: break
        faces.append(k)
    expected=[-dx+dy+2 for dx,dy in steps if (dx,dy)!=(1,-1)]+[m+n+2]
    assert sorted(faces)==sorted(expected), (steps,m,n,faces,expected)
    assert len(vertices)-(N+1)+len(faces)==2

def generate(N,m,n):
    def rec(x,y,h,steps):
        if h==0:
            if (x,y)==(n,0): yield tuple(steps)
            return
        if y>0 and x+1<=n+h-1+N:
            steps.append((1,-1)); yield from rec(x+1,y-1,h-1,steps); steps.pop()
        # y+j must be removable by remaining steps, x-i can be at most n+h-1
        for i in range(x+1):
            u=x-i
            if u>n+h-1: continue
            for j in range(h-y):
                steps.append((-i,j)); yield from rec(u,y+j,h-1,steps); steps.pop()
    yield from rec(0,m,N,[])

count=0
for N in range(0,9):
    for m,n in product(range(4),repeat=2):
        for s in generate(N,m,n):
            check(s,m,n); count+=1
print(f"Verified facial degree multiset and sphere Euler characteristic for {count:,} admissible excursions (N<=8, m,n<4)")
