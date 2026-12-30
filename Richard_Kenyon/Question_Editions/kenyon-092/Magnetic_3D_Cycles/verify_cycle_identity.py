"""Exact rational check of the one-cycle coefficient in the Dirichlet determinant."""
from fractions import Fraction as F
from itertools import permutations
from random import Random
rng=Random(9203)

def det(M):
    a=[list(map(F,r)) for r in M];n=len(a);d=F(1)
    for i in range(n):
        q=next((j for j in range(i,n) if a[j][i]),None)
        if q is None:return F(0)
        if q!=i:a[i],a[q]=a[q],a[i];d=-d
        x=a[i][i];d*=x
        for j in range(i+1,n):
            y=a[j][i]/x
            for k in range(i,n):a[j][k]-=y*a[i][k]
    return d

def inv(A):
    d=det(A);n=len(A)
    return [[(-1)**(i+j)*det([[A[r][c] for c in range(n) if c!=i] for r in range(n) if r!=j])/d for j in range(n)] for i in range(n)]

def mul(A,B):return [[sum(x*y for x,y in zip(r,col)) for col in zip(*B)]for r in A]
def tr(A):return sum(A[i][i] for i in range(len(A)))

for trial in range(120):
    n=rng.randrange(3,8);e={(i,j):rng.randrange(-4,5) for i in range(n) for j in range(i+1,n) if rng.randrange(3)}
    L=[[F(0) for _ in range(n)] for _ in range(n)];B=[[F(0) for _ in range(n)] for _ in range(n)];C=[[F(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):L[i][i]=1+sum(i in pair for pair in e) # killing one per vertex
    for (i,j),a in e.items():
        L[i][j]=L[j][i]=-1;B[i][j]=-a;B[j][i]=a;C[i][j]=C[j][i]=F(a*a,2)
    G=inv(L);Q=mul(G,B);left=tr(mul(G,C))+tr(mul(Q,Q))/2 # L1=iB, so sign flips
    right=F(0)
    for k in range(3,n+1):
        for seq in permutations(range(n),k):
            if seq[0]!=min(seq) or seq[1]>seq[-1]:continue
            links=list(zip(seq,seq[1:]+seq[:1]));
            if not all(tuple(sorted(pair)) in e for pair in links):continue
            flux=sum(e[(i,j)] if i<j else -e[(j,i)] for i,j in links)
            right+=flux*flux*det([[G[i][j] for j in seq] for i in seq])
    assert left==right,(trial,left,right)
print('120 exact rational Dirichlet log-determinant one-cycle coefficient identities passed')
