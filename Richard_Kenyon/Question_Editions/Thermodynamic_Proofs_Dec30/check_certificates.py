from pathlib import Path
import json
from itertools import product
file=Path(__file__).parent/'trimer_frame_certificates.json'
DATA=json.loads(file.read_text())

def tile_ok(t,pts,bent):
    assert len(t)==3 and len(set(t))==3
    assert all(0<=i<len(pts) for i in t)
    cells=[pts[i] for i in t]
    count=sum(abs(p[0]-q[0])+abs(p[1]-q[1])==1 for i,p in enumerate(cells) for q in cells[i+1:])
    assert count==2
    if bent:
        assert len({p[0] for p in cells})==len({p[1] for p in cells})==2

def verify_partition(tiles,pts,target,bent,sideH=None):
    used=set()
    for t in tiles:
        tile_ok(t,pts,bent)
        if sideH is not None:assert any(i<sideH for i in t)
        assert not used.intersection(t)
        used.update(t)
    assert used==target

def verify(d):
    H,W,I,lo,bent=(d[k] for k in ('H','W','I','lo','bent'))
    assert (H,W,I,lo)==((6,5,6,5) if bent else (7,5,5,5))
    safe=set(range(1<<W)) - ({19,21,22} if bent else set())
    assert safe==set(d['safe'])
    sidepts=[(x,y) for x in (0,1) for y in range(H)]
    rows=[[0]*(1<<I) for _ in range(lo,H+1)]
    seen=set()
    for h,m,n,tiles in d['side']:
        assert lo<=h<=H and 0<=m<1<<I and m<1<<h and 0<=n<1<<I
        assert (h,m,n) not in seen;seen.add((h,m,n))
        target={i for i in range(h) if not m>>i&1}|{H+i for i in range(I) if n>>i&1}
        verify_partition(tiles,sidepts,target,bent,H)
        rows[h-lo][m]|=1<<n
        assert (h-m.bit_count()+n.bit_count())%3==0
    assert rows==d['rows']
    initial=[sum(1<<m for m in safe if m.bit_count()%3==r) for r in range(3)]
    assert initial==d['initial']
    states=set(d['states'])
    assert set(initial)<=states
    for S in states:
        assert S&((1<<(1<<W))-1)
        for row in rows:
            T=0
            for m in range(1<<I):
                if S>>m&1:T|=row[m]
            assert T in states
    cornerpts=[(x,y) for y in range(H) for x in range(H)]+[(x,H) for x in range(W)]
    seen=set()
    for hole,m,n,tiles in d['corners']:
        assert hole in (0,1) and 0<=m<1<<W and n in safe
        assert (hole,m,n) not in seen;seen.add((hole,m,n))
        target=set(range(H*H))
        if hole:target.remove(H*H-1)
        target-={H*y+H-1 for y in range(W) if m>>y&1}
        target|={H*H+x for x in range(W) if n>>x&1}
        verify_partition(tiles,cornerpts,target,bent)
    assert seen=={(h,m,n) for h,m,n in product((0,1),range(1<<W),safe) if (H*H-h-m.bit_count()+n.bit_count())%3==0}
    print('PASS',H,'bent-only' if bent else 'mixed',len(d['side']),len(states),len(seen))

if __name__=='__main__':
    for d in DATA:verify(d)
