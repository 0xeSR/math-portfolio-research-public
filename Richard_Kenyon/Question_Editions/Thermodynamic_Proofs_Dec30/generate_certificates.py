import json
from functools import lru_cache
from itertools import combinations
from collections import deque
from pathlib import Path
out=Path(__file__).parent
def exact_solver(points,bent=False,sideH=None):
    ix={p:i for i,p in enumerate(points)}
    # points can use original natural order; indices = position in array.
    tiles=set()
    for i,(x,y) in enumerate(points):
        nn=[ix[p] for p in ((x-1,y),(x+1,y),(x,y-1),(x,y+1)) if p in ix]
        for j,k in combinations(nn,2):
            if bent and (points[j][0]==points[k][0] or points[j][1]==points[k][1]):continue
            if sideH is not None and min(i,j,k)>=sideH:continue
            tiles.add(tuple(sorted((i,j,k))))
    by_cell=[[] for _ in points]
    for t in sorted(tiles):
        mask=sum(1<<i for i in t)
        for i in t:by_cell[i].append((mask,t))
    @lru_cache(None)
    def solve(cur):
        if not cur:return ()
        remaining=cur;opts=None
        while remaining:
            i=(remaining&-remaining).bit_length()-1;remaining&=remaining-1
            options=[(a,t) for a,t in by_cell[i] if cur&a==a]
            if not options:return None
            if opts is None or len(options)<len(opts):opts=options
            if len(opts)==1:break
        for a,t in opts:
            rest=solve(cur^a)
            if rest is not None:return (t,)+rest
        return None
    return solve

def build(H,bent):
    W=H-1 if bent else H-2
    I=H if bent else W
    lo=H-1 if bent else H-2
    safe=[m for m in range(1<<W) if not bent or m not in (19,21,22)]
    side_solve=exact_solver([(x,y) for x in (0,1) for y in range(H)],bent,sideH=H)
    rows=[];edgecert=[]
    for h in range(lo,H+1):
        r=[]
        for m in range(1<<I):
            rn=0
            for n in range(1<<I):
                if m>=1<<h or (h-m.bit_count()+n.bit_count())%3:continue
                mask=(((1<<h)-1)^m)|(n<<H)
                wit=side_solve(mask)
                if wit is not None:
                    rn|=1<<n;edgecert.append([h,m,n,list(wit)])
            r.append(rn)
        rows.append(r)
    init=[sum(1<<m for m in safe if m.bit_count()%3==r) for r in range(3)]
    common=(1<<(1<<W))-1
    states=set(init);q=deque(init)
    while q:
        S=q.popleft();assert S&common
        for row in rows:
            R=0
            for m in range(1<<I):
                if S>>m&1:R|=row[m]
            if R not in states:states.add(R);q.append(R)
    cornerpts=[(x,y) for y in range(H) for x in range(H)]+[(x,H) for x in range(W)]
    idx={p:i for i,p in enumerate(cornerpts)}
    corner_solve=exact_solver(cornerpts,bent)
    corners=[];core=(1<<(H*H))-1
    for hole in (0,1):
        for m in range(1<<W):
            for n in safe:
                if (H*H-hole-m.bit_count()+n.bit_count())%3:continue
                mask=core
                if hole:mask^=1<<(H*H-1)
                for y in range(W):
                    if m>>y&1:mask^=1<<idx[(H-1,y)]
                for x in range(W):
                    if n>>x&1:mask|=1<<idx[(x,H)]
                wit=corner_solve(mask)
                assert wit is not None,(H,hole,m,n)
                corners.append([hole,m,n,list(wit)])
    data=dict(H=H,W=W,I=I,lo=lo,bent=bent,safe=safe,initial=init,states=sorted(states),rows=rows,side=edgecert,corners=corners)
    print(H,bent,"side witnesses",len(edgecert),"states",len(states),"corner witnesses",len(corners))
    return data

(out/'trimer_frame_certificates.json').write_text(json.dumps([build(7,False),build(6,True)],separators=(',',':'))+'\n')
