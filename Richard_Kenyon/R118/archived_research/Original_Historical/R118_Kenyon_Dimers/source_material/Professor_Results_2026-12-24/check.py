"""Exact check of the nested-squares example (standard library only, about 1 second).
Graph: vertices (r,i), r=0,1,2 (inner, middle, outer square), i in Z/4. Numbers a+b*sqrt(-5) are pairs of Fractions.
1. lists all dimer covers;  2. compares all 20 edge probabilities with the all-ones weights, exactly;
3. exact rank of the derivative, so the non-real solution moves smoothly with p (open set of p);
4. K_{3,3} with the 3x3 Fourier matrix (non-planar, smaller)."""
from fractions import Fraction as F
import itertools
class Q:
    def __init__(s,a,b=0): s.a=F(a); s.b=F(b)
    def __add__(s,o): return Q(s.a+o.a,s.b+o.b)
    def __sub__(s,o): return Q(s.a-o.a,s.b-o.b)
    def __mul__(s,o): return Q(s.a*o.a-5*s.b*o.b,s.a*o.b+s.b*o.a)
    def inv(s): n=s.a**2+5*s.b**2; return Q(s.a/n,-s.b/n)
    def __eq__(s,o): return s.a==o.a and s.b==o.b
    def __repr__(s): return f"{s.a}{'+' if s.b>=0 else ''}{s.b}*sqrt(-5)"
e=lambda u,v: frozenset((u,v))
w={}
sq=[(Q(-1,-1),Q(1,-1)),(Q(1),Q(-1)),(Q(-1,1),Q(1,1))]          # inner, middle, outer; alternate around the square
for r in range(3):
    for i in range(4):
        w[e((r,i),(r,(i+1)%4))]=sq[r][i%2]
        if r<2: w[e((r,i),(r+1,i))]=Q(2)
V=[(r,i) for r in range(3) for i in range(4)]
def covers(left):
    if not left: yield (); return
    u=left[0]
    for v in left[1:]:
        if e(u,v) in w:
            for m in covers([x for x in left if x not in (u,v)]): yield (e(u,v),)+m
M=list(covers(V)); E=list(w)
def prod(m,skip=()):
    r=Q(1)
    for x in m: r=r*w[x]
    return r
P=[prod(m) for m in M]; Z=Q(0)
for x in P: Z=Z+x
print('dimer covers:',len(M),' edges:',len(E),' Z =',Z)
S={x:Q(0) for x in E}
for m,v in zip(M,P):
    for x in m: S[x]=S[x]+v
ok=all(S[x]*Q(32)==Z*Q(sum(x in m for m in M)) for x in E)
print('all edge probabilities equal those of the all-ones weights:',ok); assert ok and len(M)==32 and len(E)==20
# derivative of (p_e) with respect to the logs of all 20 weights = covariance matrix; gauge directions are its kernel, so full rank is 9
zi=Z.inv(); p={x:S[x]*zi for x in E}
C=[]
for x in E:
    row=[]
    for y in E:
        s=Q(0)
        for m,v in zip(M,P):
            if x in m and y in m: s=s+v
        row.append(s*zi-p[x]*p[y])
    C.append(row)
rk=0
for c in range(20):
    piv=next((i for i in range(rk,20) if not C[i][c]==Q(0)),None)
    if piv is None: continue
    C[rk],C[piv]=C[piv],C[rk]; iv=C[rk][c].inv()
    for i in range(rk+1,20):
        f=C[i][c]*iv
        if not f==Q(0): C[i]=[a-f*b for a,b in zip(C[i],C[rk])]
    rk+=1
print('rank of the derivative:',rk,'(cycle space has dimension 20-12+1 = 9)'); assert rk==9
# K_{3,3}: entries are powers of omega, stored as exponent mod 3; sum of a list of cube roots of unity as (x,y)=x+y*omega
def cs(ex):
    n=[ex.count(j) for j in range(3)]; return (n[0]-n[2],n[1]-n[2])
per=[(s,sum(i*s[i] for i in range(3))%3) for s in itertools.permutations(range(3))]
print('K33 Fourier matrix permanent (x+y*omega):',cs([t for _,t in per]),' edge sums:',{cs([t for s,t in per if s[i]==j]) for i in range(3) for j in range(3)})
assert cs([t for _,t in per])==(-3,0) and all(cs([t for s,t in per if s[i]==j])==(-1,0) for i in range(3) for j in range(3))
print('ALL CHECKS PASSED')
