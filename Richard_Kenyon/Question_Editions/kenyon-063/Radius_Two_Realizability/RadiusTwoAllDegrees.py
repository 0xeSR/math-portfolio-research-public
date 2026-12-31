from fractions import Fraction as Q
from math import factorial
from itertools import combinations
def atan_bounds(z,n):
    s = sum(((-1)**k*z**(2*k+1)/ (2*k+1) for k in range(n)), Q(0))
    rem = z**(2*n+1)/(2*n+1)
    return (s-rem,s) if n%2 else (s,s+rem)
a,b=atan_bounds(Q(1,5),24); c,d=atan_bounds(Q(1,239),12)
pi=(16*a-4*d,16*b-4*c)
assert Q(314159265358979323846,10**20)<pi[0] < pi[1]<Q(314159265358979323847,10**20)
def trig(deg,isin):
    deg=(Q(deg)+180)%360-180
    x=(pi[0]+pi[1])/2*deg/180
    err=(pi[1]-pi[0])*abs(deg)/360+abs(x)**41/factorial(41)
    val=sum(((-1)**k*x**(2*k+int(isin))/factorial(2*k+int(isin)) for k in range(20+int(not isin))),Q(0))
    return val-err,val+err
def vec(deg):
    return (*trig(deg,False),*trig(deg,True))
def add(a,b):
    return tuple(x+y for x,y in zip(a,b))
def box(a):
    n=10**6
    return tuple((v*n).__floor__() if i%2==0 else (v*n).__ceil__() for i,v in enumerate(a))
def dist(a,b):
    def gap(lo,hi): return 0 if lo<=0<=hi else min(lo**2,hi**2)
    return gap(a[0]-b[1],a[1]-b[0])+gap(a[2]-b[3],a[3]-b[2])
W=[
([180,180],[[-91,-30,31,92]]*2),
([134,113,113],[[-91,-30,31,92]]*2+[[-61,0,61]]),
([106,63,63,128],[[-117,-54,9,72],[-66,-3,60],[0],[-60,3,66]]),
([105,92,65,98],[[-94,-29,36,101],[-42,23,88],[-30,35],[-30,35]]),
([100,100,80,80],[[-61,0,61]]*3+[[-31,31]])]
from pathlib import Path
lean_file = Path("RadiusTwoAllDegrees.lean")
lean_file.write_text(lean_file.read_text().split("def boxes0")[0])
for gaps,children in W:
    assert sum(gaps)==360
    vs=[(0,0,0,0)]; parents=[0]; theta=0
    for g,angs in zip(gaps,children):
        p=len(vs); v=vec(theta); vs.append(v); parents.append(0)
        for ang in angs:
            vs.append(add(v,vec(theta+ang))); parents.append(p)
        theta+=g
    boxes=[box(a) for a in vs]
    margin=min(dist(boxes[i],boxes[j]) for i,j in combinations(range(len(boxes)),2) if parents[j]!=i)
    print(tuple(map(len,children)),margin)
    assert margin>10**12
    with open("RadiusTwoAllDegrees.lean","a") as f:
        f.write("def boxes"+str(W.index((gaps,children)))+": List (Box × Nat) := [")
        f.write(", ".join("(⟨"+", ".join(map(str,a))+"⟩, "+str(p)+")" for a,p in zip(boxes,parents)))
        f.write("]\n")
        k=str(W.index((gaps,children)))
        f.write("theorem witness"+k+" : valid boxes"+k+" = true := by decide +kernel\n#print axioms witness"+k+"\n")
