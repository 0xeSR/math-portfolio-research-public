"""Shared helpers for the treewidth-2 growth experiments (no side effects on import)."""
from sp_dp import Node, INF
def pareto(pts):
    pts=sorted(pts,key=lambda p:(-p[0],p[1])); out=[]; br=INF
    for p in pts:
        if p[1]<br: out.append(p); br=p[1]
    return out
def full(F1,F2,op):
    """All combinations with provenance: (d, r, d1, d2, c1, c2) per output cost."""
    F={}
    for c1,P1 in F1.items():
        for c2,P2 in F2.items():
            acc=F.setdefault(c1+c2,[])
            for d1,r1 in P1:
                for d2,r2 in P2:
                    if op=='S': acc.append((d1+d2,max(r1-d2,r2-d1),d1,d2,c1,c2))
                    elif d2>=r1 and d1>=r2: acc.append((min(d1,d2),max(r1,r2),d1,d2,c1,c2))
    return F
def m(nd): return 1 if nd.kind=='E' else sum(m(k) for k in nd.kids)
def P(r,d): return Node('S',[Node('E',w=(d+r)//2),Node('E',w=(d-r)//2)])
def par(xs):
    t=xs[0]
    for x in xs[1:]: t=Node('P',[t,x])
    return t
def D5(n,s=1,off=0):
    """The quadratic family of Proposition D' (scaled by s, A-distances offset by off)."""
    T=2*n; H=2*(n+1); L=n*H
    A=par([P(s*L*h,s*10*L*n+off) for h in range(1,n+1)]+[P(0,s*(L*n+H*h)+off) for h in range(1,n+1)])
    B=par([P(0,s*T*h) for h in range(1,n+1)])
    return Node('S',[A,B])
