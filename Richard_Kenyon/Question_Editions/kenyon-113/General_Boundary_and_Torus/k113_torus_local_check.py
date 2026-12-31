from itertools import product
from collections import defaultdict, Counter
from math import gcd

def torus(N):
    dirs=[(1,0),(0,1),(1,1)]
    edgeid={(i,j,t):3*(i*N+j)+t for i in range(N) for j in range(N) for t in range(3)}
    def edge(i,j,t): return edgeid[i%N,j%N,t]
    def vert(i,j): return (i%N)*N+j%N
    dartv=[]
    for i in range(N):
        for j in range(N):
            for dx,dy in dirs:
                dartv.extend([vert(i,j),vert(i+dx,j+dy)])
    faces=[]
    for i in range(N):
        for j in range(N):
            faces.extend([[(edge(i,j,0),0),(edge(i+1,j,1),0),(edge(i,j,2),1)],
                          [(edge(i,j,1),0),(edge(i,j+1,0),0),(edge(i,j,2),1)]])
    corners=[]
    for face in faces:
        corners.append([(2*face[h-1][0]+(1-face[h-1][1]),2*face[h][0]+face[h][1]) for h in range(3)])
    E=3*N*N
    direct=Counter()
    marksolutions=set()
    for signs in product(range(2),repeat=E):
        darttype=[signs[d//2]^(d%2) for d in range(2*E)]
        choices=[]
        valid=True
        for corners_f in corners:
            changed=[h for h,(d,e) in enumerate(corners_f) if darttype[d]^darttype[e]]
            if len(changed)!=1:
                valid=False
                break
            choices.append(changed[0])
        if not valid: continue
        if any(len({darttype[d] for d,v in enumerate(dartv) if v==i})!=2 for i in range(N*N)):
            continue
        direct[tuple(choices)]+=1
    eligible=0
    for choices in product(range(3),repeat=len(faces)):
        count=Counter(dartv[corners[f][h][0]] for f,h in enumerate(choices))
        if any(count[v]!=2 for v in range(N*N)): continue
        eligible+=1
        graph=defaultdict(list)
        def add(d,e,bit):
            graph[d].append((e,bit)); graph[e].append((d,bit))
        for e in range(E): add(2*e,2*e+1,1)
        for f,cs in enumerate(corners):
            for h,(d,e) in enumerate(cs): add(d,e,int(h==choices[f]))
        values={0:0}
        stack=[0]
        compatible=True
        while stack:
            d=stack.pop()
            for e,bit in graph[d]:
                v=values[d]^bit
                if e in values:
                    if values[e]!=v: compatible=False
                else:
                    values[e]=v; stack.append(e)
        assert len(values)==2*E
        if compatible: marksolutions.add(choices)
    assert set(direct)==marksolutions and all(v==2 for v in direct.values())
    print(f'N={N}: direct orientation count={sum(direct.values())}, eligible corner assignments={eligible}, parity-compatible={len(marksolutions)}')

def cycles(N,s):
    def successor(v):
        i,j=v
        return (i,j+1) if j+1<N else ((i-s)%N,0)
    seen=set(); lengths=[]
    for i in range(N):
        for j in range(N):
            start=(i,j)
            if start in seen: continue
            v=start; size=0
            while v not in seen:
                seen.add(v); size+=1; v=successor(v)
            assert v==start
            lengths.append(size)
    assert len(set(lengths))==1 and lengths[0]==N*N//gcd(N,s) and len(lengths)==gcd(N,s)
    return lengths[0],len(lengths)

if __name__=='__main__':
    for N in [1,2]: torus(N)
    for N in range(3,41):
        for s in range(N): cycles(N,s)
    print('all shears N=3..40 checked')
