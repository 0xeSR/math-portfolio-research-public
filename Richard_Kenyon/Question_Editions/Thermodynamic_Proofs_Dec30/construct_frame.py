"""Construct explicit annular repairs using verified local witnesses."""
from check_certificates import DATA,verify,tile_ok
from collections import defaultdict
import random

def valid_tiling(tiles,Q,bent):
    used=set()
    for tile in tiles:
        assert len(tile)==3 and len(set(tile))==3
        assert sum(abs(p[0]-q[0])+abs(p[1]-q[1])==1 for i,p in enumerate(tile) for q in tile[i+1:])==2
        if bent:assert len({p[0] for p in tile})==len({p[1] for p in tile})==2
        assert not used.intersection(tile);used.update(tile)
    assert used==Q

def construct(L,tiles,d):
    H,W,I,lo,bent=(d[k] for k in ('H','W','I','lo','bent'))
    assert (L+2*H)%3==0
    Q={(x,y) for x in range(L) for y in range(L)}
    used={p for t in tiles for p in t}
    assert Q<=used and all(set(t)&Q for t in tiles)
    valid_tiling(tiles,used,bent)
    def R(p,j):
        x,y=p
        for _ in range(j):x,y=y,L-1-x
        return x,y
    def side(j,i,x):return R((i,L+H-1-x),j)
    def corner(j,t):
        x=t%H;y=t//H
        return R((L+H-1-x,L+H-1-y),j)
    heights=[]
    holes=[]
    for j in range(4):
        hh=[]
        for i in range(L):
            remain=[x for x in range(H) if side(j,i,x) not in used]
            assert remain==list(range(len(remain))) and lo<=len(remain)<=H
            hh.append(len(remain))
        heights.append(hh)
        hole=corner(j,H*H-1) in used
        assert {corner(j,t) for t in range(H*H) if corner(j,t) in used}==({corner(j,H*H-1)} if hole else set())
        holes.append(int(hole))
    sc={(h,m,n):ts for h,m,n,ts in d['side']}
    cc={(hole,m,n):ts for hole,m,n,ts in d['corners']}
    def side_path(j,r):
        path={m:[] for m in d['safe'] if m.bit_count()%3==r}
        for i,h in enumerate(heights[j]):
            new={}
            for m,p in path.items():
                for n in range(1<<I):
                    if (h,m,n) in sc and n not in new:new[n]=p+[(h,m,n)]
            path=new
        n=next(n for n in path if n<1<<W)
        return path[n]
    paths=[];r=0
    for j in range(4):
        p=side_path(j,r);paths.append(p)
        m=p[-1][2]
        r=(m.bit_count()-(H*H-holes[j]))%3
    assert r==0
    result=[tuple(t) for t in tiles]
    for j,p in enumerate(paths):
        for i,(h,m,n) in enumerate(p):
            for t in sc[(h,m,n)]:
                # If this is last physical side column, its next column
                # is the adjacent corner's entry edge.
                pts=[side(j,i+k//H,k%H) for k in t]
                result.append(tuple(pts))
        m=p[-1][2];n=paths[(j+1)%4][0][1]
        for t in cc[(holes[j],m,n)]:
            result.append(tuple(corner(j,k) for k in t))
    Qp={(x,y) for x in range(-H,L+H) for y in range(-H,L+H)}
    valid_tiling(result,Qp,bent)
    return result

def lpattern(x,y,flip=False,turn=False):
    base=[[(0,0),(1,0),(0,1)],[(1,1),(0,2),(1,2)]]
    if flip:base=[[(1-i,j) for i,j in t] for t in base]
    if turn:base=[[(j,i) for i,j in t] for t in base]
    return [tuple((x+i,y+j) for i,j in t) for t in base]

def random_global(seed,model):
    rng=random.Random(seed)
    # 6x6 supertiles independently choose all vertical/horizontal trimers or
    # six 2x3 rectangles tiled by randomly flipped bent pairs.
    out=[]
    for X in range(-18,36,6):
      for Y in range(-18,36,6):
        mode=rng.randrange(2 if model else 4)
        if mode in (0,1):
            turn=mode==1
            for i in range(0,6,3 if turn else 2):
              for j in range(0,6,2 if turn else 3):
                out.extend(lpattern(X+i,Y+j,bool(rng.randrange(2)),turn))
        elif mode==2:
            for i in range(6):
              for j in (0,3):out.append(tuple((X+i,Y+j+q) for q in range(3)))
        else:
            for i in (0,3):
              for j in range(6):out.append(tuple((X+i+q,Y+j) for q in range(3)))
    return out

if __name__=='__main__':
    count=0
    for d in DATA:
        verify(d)
        for seed in range(100):
            alltiles=random_global(seed,d['bent'])
            for L in ((3,6,9,12) if d['bent'] else (1,4,7,10,13)):
                a=seed%5-2;b=seed%7-3
                at=[tuple((x-a,y-b) for x,y in t) for t in alltiles]
                tiles=[t for t in at if any(0<=x<L and 0<=y<L for x,y in t)]
                construct(L,tiles,d);count+=1
    print('PASS',count,'independent assembled random local pattern repairs')
