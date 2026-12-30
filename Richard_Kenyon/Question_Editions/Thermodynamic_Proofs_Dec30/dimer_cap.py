"""Independent constructive mirror-cap check, no matching solver used."""
from itertools import product

def cap(L,holes):
    assert all(0<=x<2*L and 2*L-1-x in holes for x in holes)
    D=2*L+2
    baseline={frozenset(((x,y),(x,y+1))) for x in range(2*L) for y in range(0,D,2)}
    baseline={e for e in baseline if not any(y==0 and x in holes for x,y in e)}
    used=set(); replacement=[]
    for j,x in enumerate(sorted((x for x in holes if x<L),reverse=True)):
        xp=2*L-1-x;h=3+2*j
        region={(u,y) for u in (x,xp) for y in range(1,h-1)}|{(u,y) for u in range(x,xp+1) for y in (h-1,h)}
        assert not region&used
        used|=region
        a=[]
        for u in (x,xp):
            a.extend([((u,y),(u,y+1)) for y in range(1,h-2,2)])
            a.append(((u,h-2),(u,h-1)))
        a.extend([((u,h-1),(u+1,h-1)) for u in range(x+1,xp,2)])
        a.extend([((u,h),(u+1,h)) for u in range(x,xp+1,2)])
        assert {v for e in a for v in e}==region
        assert len(region)==2*len(a)
        replacement.extend(frozenset(e) for e in a)
    left=[]
    for e in baseline:
        if e&used:assert e<=used
        else:left.append(e)
    result=left+replacement
    target={(x,y) for x,y in product(range(2*L),range(D)) if not (y==0 and x in holes)}
    assert {v for e in result for v in e}==target and len(target)==2*len(result)
    assert all(sum(abs(a-b) for a,b in zip(*e))==1 for e in result)
    return result

if __name__=='__main__':
    nt=0
    for L in range(1,11):
        for m in range(1<<L):
            h={x for x in range(L) if m>>x&1};h|={2*L-1-x for x in h}
            cap(L,h);nt+=1
    print('PASS',nt,'all symmetric face-row masks for L=1..10')
