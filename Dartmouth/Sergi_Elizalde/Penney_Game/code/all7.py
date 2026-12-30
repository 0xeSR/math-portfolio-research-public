from itertools import permutations
from math import factorial
from spec import N
A=(1,5,2,6,3,7,4); k=7; r=[1.0]
for j in range(1,k): r.append(r[-1]/(k+j))
q=2*(k-1)/factorial(k); e=q/(1-q); aa=sum(N(A,A,j)*r[j] for j in range(1,k)); L=[]
for B in permutations(range(1,k+1)):
    if B==A: continue
    ba=sum(N(B,A,j)*r[j] for j in range(1,k)); ab=sum(N(A,B,j)*r[j] for j in range(1,k)); bb=sum(N(B,B,j)*r[j] for j in range(1,k))
    L.append(((1-(N(A,B,1)+N(B,B,1))*r[1]+e*(1+ab+bb))/(1-aa-ba-e*(1+aa+ba)),B))
L.sort(reverse=True)
for o,B in L[:9]: print('%.6f'%o,''.join(map(str,B)))
