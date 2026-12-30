"""Independent global assembly checker (different from local certificate checker)."""
import json, random, sys
from pathlib import Path
P=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('trimer_frame_certificates.json')
D=json.loads(P.read_text())
rng=random.Random(154155)

def test(d,L,heights,holes):
    H,I,W,bent=(d[k] for k in ('H','I','W','bent'))
    M=L+2*H
    def rot(pt,k):
        x,y=pt
        for _ in range(k): x,y=y,M-1-x
        return x,y
    side={(h,m,n):t for h,m,n,t in d['side']}
    corner={(z,m,n):t for z,m,n,t in d['corners']}
    by_h={}
    for h,m,n in side:
        by_h.setdefault((h,m),[]).append(n)
    r=0; paths=[]
    for hs,hole in zip(heights,holes):
        cur={m:[] for m in d['safe'] if m.bit_count()%3==r}
        for h in hs:
            new={}
            for m,pre in cur.items():
                for n in by_h.get((h,m),[]):
                    if n not in new:new[n]=pre+[(h,m,n)]
            cur=new
        out=next(n for n in cur if n<1<<W)
        path=cur[out]; paths.append(path)
        r=(out.bit_count()-(H*H-hole))%3
    assert r==0
    tiles=[]
    for k,(hs,hole,path) in enumerate(zip(heights,holes,paths)):
        for j,key in enumerate(path):
            for triple in side[key]:
                tiles.append(tuple(rot((i%H,H+j+i//H),k) for i in triple))
        incoming=paths[(k-1)%4][-1][2]
        outgoing=path[0][1]
        outgoing_hole=holes[(k-1)%4] # corner area preceding side k
        for triple in corner[(outgoing_hole,incoming,outgoing)]:
            tiles.append(tuple(rot((i%H,i//H),k) for i in triple))
        # hole assignment used below corrected via target independently.
    # The hole list is indexed after each side; corners are located before each side.
    target=set()
    for k,(hs,path) in enumerate(zip(heights,paths)):
        target.update(rot((x,H+j),k) for j,h in enumerate(hs) for x in range(h))
        hole=holes[(k-1)%4]
        target.update(rot((x,y),k) for x in range(H) for y in range(H) if not(hole and x==H-1 and y==H-1))
    used=set()
    for t in tiles:
        assert len(set(t))==3 and not used.intersection(t)
        assert sum(abs(a[0]-b[0])+abs(a[1]-b[1])==1 for n,a in enumerate(t) for b in t[n+1:])==2
        if bent: assert len({a[0] for a in t})==len({a[1] for a in t})==2
        used.update(t)
    assert used==target

for d in D:
    H,lo=d['H'],d['lo']
    cnt=0
    for L in [1,2,3,4,5,6,7,8,11,17,23,40,100]:
        for _ in range(30):
            heights=[[rng.randint(lo,H) for _ in range(L)] for _ in range(4)]
            holes=[rng.randrange(2) for _ in range(4)]
            while (sum(map(sum,heights))+4*H*H-sum(holes))%3:
                holes=[rng.randrange(2) for _ in range(4)]
            test(d,L,heights,holes);cnt+=1
    print(f"PASS {cnt} independent assembled geometric cases, H={H}, bent={d['bent']}")
# independent residual 9x9 check
tiles=json.loads(P.with_name('bent9.json').read_text());used=set()
for t in tiles:
    assert len(set(t))==3 and not used.intersection(t)
    a=[(i%9,i//9) for i in t]
    assert len({x for x,y in a})==len({y for x,y in a})==2
    assert sum(abs(p[0]-q[0])+abs(p[1]-q[1])==1 for n,p in enumerate(a) for q in a[n+1:])==2
    used.update(t)
assert used==set(range(81)); print("PASS bent 9x9 residual exact cover")
