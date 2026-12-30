"""Follow the written proof literally on tournaments in which each vertex has a transitive
out-neighbourhood or a transitive in-neighbourhood, build the 3-colouring, check every lemma."""
import random,sys,time
from structured_lib import instance,trans
def order(D,S):return sorted(S,key=lambda a:-sum(D[a][b] for b in S))          # source first
def components(D,S):                                                             # strong components in order
    S=sorted(S,key=lambda a:-sum(D[a][b] for b in S));out=[];cur=[];n=len(S);tot=0
    for i,a in enumerate(S):
        cur.append(a);tot+=sum(D[a][b] for b in S)
        k=i+1
        if tot==k*(k-1)//2+k*(n-k):out.append(cur);cur=[]
    return out
def roundorder(D,C):
    v=C[0];o=[v]+order(D,[x for x in C if D[v][x]])+order(D,[x for x in C if D[x][v]]);m=len(o)
    for i,a in enumerate(o):
        N=[j for j in range(1,m) if D[a][o[(i+j)%m]]];assert N==list(range(1,len(N)+1)) and N
    return o
def colour(D,n):
    V=range(n)
    P=[v for v in V if trans(D,[x for x in V if D[v][x]])];Q=[v for v in V if v not in P]
    assert all(trans(D,[x for x in V if D[x][v]]) for v in Q)
    def two(R,rev):
        A=(components(D,R)[-1] if rev else components(D,R)[0]);c=A[0]
        X=[x for x in R if (D[x][c] if rev else D[c][x])]+[c];return X,[x for x in R if x not in X]
    if trans(D,Q):return (*two(P,False),Q),'Q transitive'
    if trans(D,P):return (P,*two(Q,True)),'P transitive'
    C=components(D,P)[0];L=[x for x in P if x not in C];E=components(D,Q)[-1];M=[x for x in Q if x not in E]
    assert len(C)>=3 and len(E)>=3 and trans(D,L) and trans(D,M)
    c=roundorder(D,C);r=roundorder(D,E);m=len(c);mm=len(r);pos={x:i for i,x in enumerate(c)};ps={x:i for i,x in enumerate(r)}
    O=lambda x:[y for y in E if D[x][y]];I=lambda y:[x for x in C if D[x][y]]
    sink=lambda S:order(D,S)[-1];source=lambda S:order(D,S)[0]
    for y in E:                                                                 # Lemma (a),(b)
        if I(y):
            assert not any(D[l][y] for l in L);s=source(I(y));assert sorted((pos[x]-pos[s])%m for x in I(y))==list(range(len(I(y))))
    for x in C:
        if O(x):s=source(O(x));assert sorted((ps[y]-ps[s])%mm for y in O(x))==list(range(len(O(x))))
    gap=[i for i in range(m) if not set(O(c[i]))&set(O(c[(i+1)%m]))]
    if gap:
        case='gap';a=c[gap[0]];NN=[x for x in C if D[x][a]];p=source(NN);U=NN+[a]
    else:
        case='winding';e={x:sink(O(x)) for x in C};dl=[(ps[e[c[(i+1)%m]]]-ps[e[c[i]]])%mm for i in range(m)]
        for i in range(m):assert len(set(O(c[(i+1)%m]))-set(O(c[i])))==dl[i]
        assert sum(dl)==mm
        good=[]
        for p in C:
            a=sink([x for x in C if D[p][x]])
            if not D[e[a]][e[p]]:good.append(p)
        assert good,'winding argument fails';p=good[0];U=[p]+[x for x in C if D[p][x]]
    X=[x for x in C if x not in U];assert trans(D,X) and trans(D,U)
    both=[y for y in E if not D[p][y] and any(D[u][y] for u in U) and any(D[x][y] for x in X)]
    if O(p):ee=sink(O(p));assert all(D[ee][y] for y in both);q=sink([y for y in E if D[ee][y]])
    else:assert not both;q=E[0]
    W=U+L+O(p);Nq=[y for y in E if D[q][y]]
    S1=W+[y for y in Nq if y not in W and all(D[y][w] for w in W)];S2=[q]+[x for x in V if D[x][q]]
    return (S1,S2,[x for x in V if x not in S1 and x not in S2]),case
if __name__=="__main__":
    seed=int(sys.argv[1]);limit=float(sys.argv[2]);nmax=int(sys.argv[3]);R=random.Random(1000+seed);t0=time.time();st={}
    while time.time()-t0<limit:
        D,n,*_=instance(R,nmax)
        if R.random()<.5:D=[[D[j][i] for j in range(n)] for i in range(n)]        # reversal
        pi=list(range(n));R.shuffle(pi);D=[[D[pi[i]][pi[j]] for j in range(n)] for i in range(n)]
        S,case=colour(D,n)
        assert set(S[0])|set(S[1])|set(S[2])==set(range(n)) and all(trans(D,s) for s in S)
        st[case]=st.get(case,0)+1
    print("seed",seed,"nmax",nmax,st,"all colourings valid")
