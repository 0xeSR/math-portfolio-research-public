import sys
from itertools import permutations
from spec import N, rot, bounds
k=int(sys.argv[1]); p=int(sys.argv[2]); P=int(sys.argv[3]); n=0; w=(9,); bad=[]; ex=[]
for i,A in enumerate(permutations(range(1,k+1))):
    if A[0]>k+1-A[0] or tuple(k+1-a for a in A)<A or i%P!=p: continue
    n+=1; R=rot(A)
    if N(R,R,1) or N(A,R,1): ex.append(A); continue
    lo,ne,fa,_=bounds(A); z=lo/max(ne,fa); w=min(w,(z,A)); 
    if z<=1: bad.append(A)
print(k,p,'classes',n,'exceptional',ex,'undecided',len(bad),'worst',w)
