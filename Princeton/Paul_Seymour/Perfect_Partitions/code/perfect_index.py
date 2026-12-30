"""2018-6(e). Points in R^(I u J), |I|=|J|=m; A: comparable on I, B: comparable on J; G=A u B.
Types = sign vectors up to global sign.  Check the two 5-point configurations and, for m=3, every 2-colouring of the types."""
import itertools,random
E5=[(1,2),(2,3),(4,3),(4,5),(1,5)];N5=[(1,3),(1,4),(2,4),(2,5),(3,5)]
def sg(o,u,v):return 1 if o.index(u)<o.index(v) else -1
def ty(orders,u,v):return tuple(sg(o,u,v) for o in orders)
def norm(t):return t if t[0]==1 else tuple(-x for x in t)
def const(t):return len(set(t))==1
def inG(t,m):return const(t[:m]) or const(t[m:])
def mix(sig,tau):   # edges of types (sig,+) and (+,tau)
    I=[[4,1,5,2,3] if s==1 else [2,3,5,1,4] for s in sig];J=[[1,2,4,5,3] if s==1 else [4,3,1,5,2] for s in tau];return I+J
def linext(rel):
    for o in itertools.permutations(range(1,6)):
        if all(o.index(a)<o.index(b) for a,b in rel):return list(o)
def bb(sig,tau,rho): # edges (sig,+),(tau,+), missing chord (rho,+)
    I=[]
    for s,t,r in zip(sig,tau,rho):
        rel=[(1,2,s),(2,3,t),(1,3,r),(4,3,s),(4,5,s),(1,5,s)];I.append(linext([(a,b) if q==1 else (b,a) for a,b,q in rel]))
    return I+[[4,1,5,2,3]]+[[1,2,4,3,5]]*(len(sig)-1)
for m in (2,3,4,5):
    cube=list(itertools.product((1,-1),repeat=m));nc=[s for s in cube if not const(s)];p=(1,)*m;n1=n2=0
    for s in nc:
        for t in nc:
            o=mix(s,t);e={norm(ty(o,u,v)) for u,v in E5};assert e=={norm(s+p),norm(p+t)};assert all(not inG(ty(o,u,v),m) for u,v in N5);n1+=1
    for s in nc:
        for t in nc:
            for r in itertools.product(*[(a,) if a==b else (1,-1) for a,b in zip(s,t)]):
                o=bb(s,t,r);assert {norm(ty(o,u,v)) for u,v in E5}=={norm(s+p),norm(t+p)};assert norm(ty(o,1,3))==norm(r+p)
                assert all(not const(ty(o,u,v)[m:]) for u,v in N5[1:]);n2+=1
    print("m",m,"configurations of the first kind",n1,"second kind",n2,"all correct")
m=3;p=(1,)*m;cube=list(itertools.product((1,-1),repeat=m));nc=[s for s in cube if not const(s)]
T=sorted({norm(t) for t in itertools.product((1,-1),repeat=2*m) if inG(t,m)});ix={t:i for i,t in enumerate(T)}
conf=[]
sw=lambda o:o[m:]+o[:m]
def add(o):
    e={norm(ty(o,u,v)) for u,v in E5};f={norm(ty(o,u,v)) for u,v in N5};f={x for x in f if x in ix};conf.append((sum(1<<ix[x] for x in e),sum(1<<ix[x] for x in f)))
for s in nc:
    for t in nc:
        add(mix(s,t))
        for r in itertools.product(*[(a,) if a==b else (1,-1) for a,b in zip(s,t)]):o=bb(s,t,r);add(o);add(sw(o))
full=(1<<len(T))-1;bad=0
for c in range(1<<(len(T)-1)):
    if not any(((cl&e)==e and not cl&f) for cl in (c,full^c) for e,f in conf):bad+=1
print("m=3:",len(T),"types,",1<<(len(T)-1),"partitions into 2 classes, without an induced C5:",bad)
