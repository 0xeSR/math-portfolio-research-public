"""Question 4, literal form: can a 3-connected redundantly rigid G containing triangle T be reached from K4>T
by edge additions and edge splits (1-extensions) that never split an edge of T?  Exhaustive for n<=7."""
import networkx as nx,itertools,random,sys
from functools import lru_cache
P=2**31-1;rr=random.Random(11);X=[(rr.randrange(P),rr.randrange(P)) for _ in range(12)]
def rank(E,n):
    M=[]
    for a,b in E:
        r=[0]*(2*n);dx=(X[a][0]-X[b][0])%P;dy=(X[a][1]-X[b][1])%P;r[2*a]=dx;r[2*a+1]=dy;r[2*b]=-dx%P;r[2*b+1]=-dy%P;M.append(r)
    k=0
    for c in range(2*n):
        i=next((i for i in range(k,len(M)) if M[i][c]),None)
        if i is None:continue
        M[k],M[i]=M[i],M[k];iv=pow(M[k][c],-1,P);M[k]=[v*iv%P for v in M[k]]
        for j in range(k+1,len(M)):
            y=M[j][c]
            if y:M[j]=[(s-y*t)%P for s,t in zip(M[j],M[k])]
        k+=1
    return k
def good(E,n):
    G=nx.Graph(E)
    if len(G)<n or nx.node_connectivity(G)<3:return False
    return all(rank([f for f in E if f!=e],n)==2*n-3 for e in E)
def norm(E,V):  # relabel to 0..k-1 keeping triangle nodes 0,1,2
    m={v:i for i,v in enumerate(sorted(V))};return tuple(sorted(tuple(sorted((m[a],m[b]))) for a,b in E))
T={(0,1),(0,2),(1,2)}
@lru_cache(None)
def reach(E,n):
    if n==4:return len(E)==6
    for e in E:
        if e not in T:
            F=tuple(f for f in E if f!=e)
            if len(F)>=2*n-2 and good(F,n) and reach(F,n):return True
    for v in range(3,n):
        N=[a if b==v else b for a,b in E if v in(a,b)]
        if len(N)==3:
            for x,y in itertools.combinations(sorted(N),2):
                if (x,y) in E or (x,y) in T:continue
                F=norm([f for f in E if v not in f]+[(x,y)],[u for u in range(n) if u!=v])
                if good(F,n-1) and reach(F,n-1):return True
    return False
from networkx.generators.atlas import graph_atlas_g
c=dict(graphs=0,triangles=0,reached=0);bad=[]
for G in graph_atlas_g():
    n=len(G)
    if n<4 or G.number_of_edges()<2*n-2 or nx.node_connectivity(G)<3:continue
    E=tuple(sorted(tuple(sorted(e)) for e in G.edges))
    if n>4 and not good(E,n):continue
    c['graphs']+=1
    for t in itertools.combinations(range(n),3):
        if all(G.has_edge(*e) for e in itertools.combinations(t,2)):
            c['triangles']+=1;o=list(t)+[v for v in range(n) if v not in t];m={v:i for i,v in enumerate(o)}
            F=tuple(sorted(tuple(sorted((m[a],m[b]))) for a,b in E))
            if reach(F,n):c['reached']+=1
            else:bad.append((E,t))
print(c);print("not reachable:",len(bad),bad[:5])
