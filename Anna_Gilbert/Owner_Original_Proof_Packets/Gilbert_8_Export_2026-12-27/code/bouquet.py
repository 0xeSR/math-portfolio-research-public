"""k cycles of length L glued at vertex 0. Exact E delta_fp over all ordered 4-tuples, and the proved
lower bound on the average error of EVERY tree: restrict to one cycle and use err >= (1/3) E delta."""
from fractions import Fraction as F
from itertools import combinations
def dist(k,L):
    V=[(0,0)]+[(c,i) for c in range(k) for i in range(1,L)]
    h=lambda v:min(v[1],L-v[1])
    def d(a,b):
        if a==b: return 0
        if a[1]==0 or b[1]==0 or a[0]!=b[0]: return h(a)+h(b)
        t=abs(a[1]-b[1]); return min(t,L-t)
    return V,d
def Edelta(V,d):
    n=len(V); D=[[d(a,b) for b in V] for a in V]; tot=0
    for x,y,z,w in combinations(range(n),4):
        s=sorted((D[x][y]+D[z][w],D[x][z]+D[y][w],D[x][w]+D[y][z])); tot+=s[2]-s[1]
    return F(24*tot,2*n**4)          # tuples with a repeated point have delta 0
for L in (4,5,6,8):
    V1,d1=dist(1,L); e1=Edelta(V1,d1)
    for k in (1,2,4,8,12):
        if k*(L-1)>60: continue
        V,d=dist(k,L); n=len(V); e=Edelta(V,d)
        # pairs inside cycle c (incl. vertex 0): L^2 ordered pairs, average error >= e1/3; cycles share only (0,0)
        low=F(k*L*L,n*n)*e1/3
        print(f"L={L} k={k:2d} n={n:3d}  E delta={float(e):.5f}  every tree's avg error >= {float(low):.5f}  ratio >= {float(low/e):.3f}  ratio/n={float(low/e/n):.4f}")
