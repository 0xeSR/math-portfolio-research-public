"""Reproduce the three small square-tile computations from integer data.
All coordinates of tile vertices, cell centers and translations are doubled.
The proof of the reduction to these tables is in square_web.md.
"""
from itertools import product
if not __debug__:raise RuntimeError("run without -O")
# indices -3, -2, -1, 0, 1, 2 with the first one a vertical line
cs={-3:(0,-1,0),-2:(1,1,2),-1:(1,1,0),0:(4,1,4),1:(12,7,12),2:(33,17,30)}
parents={0:(-3,-2,-1),1:(0,-2,-1),2:(1,-1,0)}
tables={
0:[[0,1,2],[0,1,1],[0,0,0]],
1:[[None,9,12,15,None],[5,7,10,12,15],[3,5,7,9,11],[1,2,4,5,7],[None,-1,0,1,None]],
2:[[None,None,-11,-9,-7,None,None,None],[None,-9,-8,-6,-5,-3,-1,None],
[None,-6,-5,-4,-3,-1,0,2],[-3,-3,-2,-2,-1,0,1,2],[0,0,0,0,0,1,1,2],
[3,2,2,1,1,1,1,None],[None,4,3,2,2,1,1,None],[None,None,None,3,2,1,None,None]]}
def add(A,B):return A[0]+B[0],A[1]+B[1]
def scale(k,A):return k*A[0],k*A[1]
def sub(A,B):return add(A,scale(-1,B))
def rot(v):return -v[1],v[0]
def shift(S,v):return {add(z,v) for z in S}
def vec(i,j):
 a,b,c=cs[i];d,e,f=cs[j]
 return next((x,y)for x,y in product(range(-10,11),repeat=2)if x*x-y*y==b*d-a*e and 2*x*y==c*d-a*f)
def stencil(n):
    p=parents[n]
    for j in range(3):
        i,k,l=p[j:]+p[:j]
        v=vec(l,k)
        u=sub(v,rot(v))
        yield i,u
        yield i,scale(-1,u)
F={-3:set(),-2:{(0,0)},-1:{(0,0)}}
for n in range(3):
    F[n]=set.union(*(shift(F[i],u)for i,u in stencil(n)))
    assert len(F[n])==cs[n][0]
corners=set(product((-1,1),repeat=2))
steps=[(2,0),(0,2),(-2,0),(0,-2)]
def footprint(n,v=(0,0)):
    return shift({add(z,t)for z in F[n] for t in corners},v) if n!=-3 else {v}
def internal(n,v=(0,0)):
    return shift({z for z in footprint(n)if shift(corners,z)<=F[n]},v)
def rim(n,v=(0,0)):
    return footprint(n,v)-internal(n,v)
def straight(n,z):
    C=F[n]&shift(corners,z)
    return len(C)==2 and len({x[1]for x in C})==1
def axis(L):
    z,=set.intersection(*(footprint(*i)for i in L))
    S=[shift(F[a],u)&shift(corners,z)for a,u in L]
    assert sorted(map(len,S))==[1,1,2] and len(set.union(*S))==4
    t=next(x for x in S if len(x)==2)
    return 'H' if len({y for x,y in t})==1 else 'V'
def triples(n):
    p=parents[n];v=[vec(k,n)for k in p]
    for c,d in product((1,-1),repeat=2):
        u,w,z=v[0],scale(c,v[1]),scale(d,v[2])
        if add(add(u,w),z)==(0,0): break
    V=[u,w,z];Y=(n,(0,0))
    out=['','','']
    for i in range(3):
        u=V[i]; w=V[(i+1)%3];k=p[i];l=p[(i+1)%3]
        T=(k,add(u,rot(u)))
        out[0]+=axis([Y,(n,scale(2,u)),(n,scale(-2,w))])
        if k!=-3:out[1]+=axis([Y,(n,scale(2,u)),T])
        if k!=-3 and l!=-3:out[2]+=axis([Y,T,(l,sub(w,rot(w)))])
    assert all(s==letter*len(s)for s,letter in zip(out,'VVH'))
    return out
def lap(n,z):
    # LPS boundary value and Lemma 10.3. Recurse only on strict interiors.
    if z in rim(n):return 1
    k=sum(z in rim(i,u)for i,u in stencil(n) if i!=-3)
    if k>=2:return 3-k-int(z==(0,0))
    i,u=next((i,u)for i,u in stencil(n)if z in internal(i,u))
    return lap(i,sub(z,u))
def check(n):
    m=cs[n][0]
    rows=tables[n]
    g={(2*x+1-len(row),len(rows)-1-2*y):a for y,row in enumerate(rows)
       for x,a in enumerate(row)if a!=None}
    assert set(g)==footprint(n)
    dx,dy=steps[:2]
    P={z:((0,1) if straight(n,z)else(1,0)) for z in rim(n)}
    for z in internal(n):
        P[z]=tuple(g[add(z,v)]+g[sub(z,v)]-2*g[z] for v in [dx,dy])
        assert sum(P[z])==lap(n,z)
    # Map all triples to the lattice torus, by their images under the rational Hessian.
    _,b,c=cs[n]
    def key(z):
        x,y=z
        return ((1+b)*x+c*y)%(4*m),(c*x+(1-b)*y)%(4*m)
    D={key(z):v for z,v in P.items()}
    assert len(D)==m and all(D[key(z)]==v for z,v in P.items())
    M={}
    for a in F[n]:
        z=sub(a,(1,1))
        M[key(z)]=g[add(a,(1,1))]+g[z]-g[add(z,dx)]-g[add(z,dy)]
    assert len(M)==m and set(M.values())<={0,1}
    assert 2*sum(v[0]for v in D.values())==1+b
    assert 2*sum(v[1]for v in D.values())==1-b
    assert 2*sum(M.values())==c
    for z in P:
        for i,v in enumerate((dx,dy)):
            assert D[key(add(z,(dy,dx)[i]))][i]-D[key(z)][i]==M[key(z)]-M[key(sub(z,v))]
    masks={(1,0):[15],(0,1):[5,7,13,15],(0,0):[5,7,11,13,14,15],
           (0,-1):[3,5,6,7,9,10,11,12,13,14,15],(-1,-1):list(range(1,16))}
    T=list(stencil(n));J=internal(n)
    logs=[]
    for s in range(-1,6):
        A=set()
        if s>=0:
            A={z for z in rim(n)if [k for k,u in enumerate(T)if z in footprint(*u)]==[s]}
        live=J|A
        while True:
            drop=set()
            for z in live&J:
                h=sum(1<<i for i,v in enumerate(steps) if add(z,v)in live)
                if not any(t&h==t for t in masks[P[z]]):drop.add(z)
            if not drop:break
            live-=drop
        assert live&J<=(internal(*T[s])if s>=0 else set())
        logs.append((len(A),len(live&J)))
    print(n,'triples',triples(n),'caps',logs)
if __name__=='__main__':
    for n in range(3):check(n)

