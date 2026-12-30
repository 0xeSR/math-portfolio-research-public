# checks every table entry used in the hand proof of the counterexample
from itertools import permutations
from collections import defaultdict
R=[0,0,0,2,7,2,2,5,5]
own=[o for o in sorted(set(permutations((0,0,0,1,1,1,2,2,2)))) if o[-1]==0]   # last owner = J (thief 0)
T=defaultdict(set)
for o in own:
    c=sum(o[i]!=o[i+1] for i in range(8))
    d=[(sum(v for v,x in zip(R,o) if x==j),max(v for v,x in zip(R,o) if x==j)) for j in range(3)]
    T[c].add((d[0],tuple(sorted(d[1:],reverse=True))))
for c in (2,3): print(c,sorted(T[c]))
# (3,3) without junction cut
bad=0
for J,o in T[3]:
    for J2,o2 in T[3]:
        for p in (o2,o2[::-1]):
            b=[(J[0]+J2[0],max(J[1],J2[1]))]+[(a[0]+x[0],max(a[1],x[1])) for a,x in zip(o,p)]
            if max(s-m for s,m in b)<=min(s for s,m in b): bad+=1
print('EF1 in case (3,3):',bad)
# case (2,<=3) with any junction, and (2,4) with blue first owner = red last owner
red=(0,0,0,1,1,1,2,2,2); B=R[::-1]; n1=n2=0; survivors=[]
for o in sorted(set(permutations((0,0,0,1,1,1,2,2,2)))):
    c=sum(o[i]!=o[i+1] for i in range(8)); d=[(sum(v for v,x in zip(R+B,red+o) if x==j),max(v for v,x in zip(R+B,red+o) if x==j)) for j in range(3)]
    ef=max(s-m for s,m in d)<=min(s for s,m in d)
    if c<=3: n1+=ef
    if c==4 and o[0]==2: n2+=ef
print('EF1 in case (2,<=3):',n1,' in case (2,4) without junction cut:',n2)
