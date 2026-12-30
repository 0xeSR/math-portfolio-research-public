import itertools
from pysat.solvers import Glucose4
def round_t(R,m):
    while True:
        p=sorted(R.random() for _ in range(m))
        D=[[i!=j and (p[j]-p[i])%1<.5 for j in range(m)] for i in range(m)]
        if all(any(r) for r in D) and all(any(D[i][j] for i in range(m)) for j in range(m)):return D
def trans(D,S):
    S=list(S);return sorted(sum(D[a][b] for b in S) for a in S)==list(range(len(S)))
def col3(D,n,k=3):
    s=Glucose4();v=lambda x,i:x*k+i+1
    for x in range(n):s.add_clause([v(x,i) for i in range(k)])
    s.add_clause([1])
    for x,y,z in itertools.combinations(range(n),3):
        if D[x][y]==D[y][z]==D[z][x]:
            for i in range(k):s.add_clause([-v(x,i),-v(y,i),-v(z,i)])
    r=s.solve();s.delete();return r
def instance(R,nmax):
    c=R.randint(3,nmax);e=R.randint(3,nmax);l=R.choice([0,0,1,2,3,4]);m=R.choice([0,0,1,2,3,4]);n=c+l+m+e
    C=list(range(c));L=list(range(c,c+l));M=list(range(c+l,c+l+m));E=list(range(c+l+m,n))
    A=round_t(R,c);B=round_t(R,e);D=[[False]*n for _ in range(n)]
    for i in range(c):
        for j in range(c):D[i][j]=A[i][j]
        for x in L:D[i][x]=True
    for i,x in enumerate(L):
        for y in L[i+1:]:D[x][y]=True
    for i,x in enumerate(M):
        for y in M[i+1:]+E:D[x][y]=True
    for i in range(e):
        for j in range(e):D[E[i]][E[j]]=B[i][j]
    P=C+L;Q=M+E
    for x in P:
        for y in Q:D[y][x]=True
    def okp(x):return trans(D,[y for y in range(n) if D[x][y]])
    def okq(y):return trans(D,[x for x in range(n) if D[x][y]])
    def flip(x,y):
        D[x][y]=True;D[y][x]=False
        if okp(x) and okq(y) and all(okp(z) for z in P if D[z][x] and D[z][y]) and all(okq(z) for z in Q if D[y][z] and D[x][z]):return True
        D[x][y]=False;D[y][x]=True;return False
    cells=[(x,y) for x in P for y in Q];R.shuffle(cells)
    if R.random()<.5:
        for _ in range(2):
            for x,y in cells:
                if not D[x][y]:flip(x,y)
    else:
        for _ in range(R.randint(1,3)):
            i,j=R.randrange(c),R.randrange(e)
            for _ in range(R.randint(5,4*(c+e))):
                i=(i+R.choice([0,0,1]))%c;j=(j+R.choice([0,1]))%e
                if not D[C[i]][E[j]]:flip(C[i],E[j])
        for x,y in cells[:R.randint(0,len(cells))]:
            if not D[x][y]:flip(x,y)
    assert all(okp(x) for x in P) and all(okq(y) for y in Q)
    return D,n,C,L,M,E
