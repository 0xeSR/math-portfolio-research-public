from fractions import Fraction as F
from itertools import combinations
from random import Random
def solve(G,n,values):
    interior=[i for i in range(n) if i not in values]
    rows={i:[F(0)]*(len(interior)+1) for i in interior}
    for u,v in G:
        for i,j in [(u,v),(v,u)]:
            if i not in rows: continue
            rows[i][interior.index(i)]+=1
            if j in rows: rows[i][interior.index(j)]-=1
            else: rows[i][-1]+=values[j]
    A=[rows[i] for i in interior]
    for k in range(len(A)):
        pos=next(j for j in range(k,len(A)) if A[j][k])
        A[pos],A[k]=A[k],A[pos]
        d=A[k][k]; A[k]=[x/d for x in A[k]]
        for j in range(len(A)):
            if j==k: continue
            d=A[j][k]; A[j]=[a-d*b for a,b in zip(A[j],A[k])]
    return {**values,**{i:r[-1] for i,r in zip(interior,A)}}
def current(G,i,u):
    return sum((u[i]-u[v] if x==i else u[i]-u[x] if v==i else 0 for x,v in G),F(0))
def ge_phi_inv(q,k):
    a,b=F(1),F(0)
    for _ in range(k): a,b=(-a+5*b)/2,(a-b)/2
    # q-a >= b sqrt5, exact sign separation
    d=q-a
    if b>=0: return d>=0 and d*d>=5*b*b
    return d>=0 or d*d<=5*b*b
def check(G,n):
    # connected to terminals
    u=solve(G,n,{0:F(0),1:F(0),2:F(1)})
    c=-current(G,1,u); b=-current(G,0,u)
    u=solve(G,n,{0:F(1),1:F(0),2:F(0)})
    a=-current(G,1,u)
    assert min(a,b,c)>=0 and a+b<=len(G)
    if not c:return False
    assert ge_phi_inv(c,len(G)),(G,c)
    w,v=F(7,3),F(5,4)
    x=(1+a/c)*w+(a+b+a*b/c)*v; y=w/c+(1+b/c)*v
    assert x-w==a*y+b*v and w==c*(y-v)-b*v
    assert (1+a/c)*(1+b/c)-(a+b+a*b/c)/c==1
    # Independent path grounding
    path=[1]; todo=[[1]]; seen={0,1}
    while todo:
        path=todo.pop(0)
        if path[-1]==2: break
        for z in range(n):
            if z not in seen and (tuple(sorted((path[-1],z))) in G):
                todo.append(path+[z]);seen.add(z)
    assert path[-1]==2
    k=len(path)-1; u0=F(0); I=F(1); shunts=0
    for j in range(1,k+1):
        i,z=path[j-1:j+1]; mult=G.count(tuple(sorted((i,z))))
        u0+=I/mult
        if j<k:
            s=sum(z in e and any(t not in path for t in e) for e in G)
            I+=s*u0;shunts+=s
    assert k+shunts<=len(G) and c>=1/u0 and ge_phi_inv(1/u0,k+shunts)
    return True
rng=Random(231807)
num=0; pos=0
for n in range(3,6):
    E=list(combinations(range(n),2))
    for mask in range(1<<len(E)):
        G=[e for i,e in enumerate(E) if mask>>i&1]
        nodes={0,1,2}
        while True:
            new=nodes|{u for e in G if set(e)&nodes for u in e}
            if new==nodes:break
            nodes=new
        if len(nodes)!=n:continue
        num+=1;pos+=check(G,n)
for n in range(3,15):
    for _ in range(150):
        # connected multigraph, add arbitrary parallel edges
        G=[tuple(sorted((i,rng.randrange(i)))) for i in range(1,n)]
        G += [tuple(sorted(rng.sample(range(n),2))) for _ in range(rng.randrange(2*n+1))]
        num+=1;pos+=check(G,n)
print(f'{num} exact rational networks (including {pos} positive BC transfer) passed response inversion, path domination and golden bound.')
