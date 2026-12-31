"""Exact finite checks of the local run-shift embedding (not a surface theorem)."""
from itertools import product

def check(P, labels, y, x):
    assert labels[y%P]=='A' and labels[x%P]=='A'
    start={j for j in range(y+1,x) if labels[j%P]=='H'}|{x}
    goal=(start-{x})|{y}
    runs=[]
    for j in sorted(start):
        if runs and j==runs[-1][-1]+1:
            runs[-1].append(j)
        else:runs.append([j])
    assert max(map(len,runs))<=2*P+2
    pos=set(start)
    crossings={j:0 for j in range(y+1,x+1)}
    def row(moves):
        nonlocal pos
        assert len({a for a,b in moves})==len(moves)
        assert all(a in pos for a,b in moves)
        covered=set()
        for a,b in moves:
            assert a>b and b not in pos
            sites=set(range(b,a+1))
            assert not (sites-{a})&pos
            assert not sites&covered
            covered|=sites
            for k in range(b+1,a+1):crossings[k]+=1
        pos=(pos-{a for a,b in moves})|{b for a,b in moves}
        assert len(pos)==len(start)
    for k in range(max(map(len,runs))):
        row([(r[k],r[k]-1) for r in runs if k<len(r)])
    final=[]
    for j,r in enumerate(runs):
        a=r[0]-1
        b=y if j==0 else runs[j-1][-1]
        assert a>=b
        if a>b:final.append((a,b))
    row(final)
    assert pos==goal
    assert all(v==1 for v in crossings.values())

n=0
for P in range(1,7):
  for labels in product('AHL', repeat=P):
    if 'A' not in labels:continue
    for a,left in enumerate(labels):
      if left!='A':continue
      # segments of up to 8 periods, including many high runs/gaps
      for b in range(a+1,a+8*P+1):
        if labels[b%P]=='A':
          check(P,labels,a,b);n+=1
print(f"{n} exact segment checks passed; vertex-disjoint rows, final occupancy, every internal cut has crossing count 1.")
