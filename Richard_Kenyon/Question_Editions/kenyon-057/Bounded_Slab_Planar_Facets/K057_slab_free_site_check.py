from itertools import product
from fractions import Fraction
ncase=0
for n in range(2,7):
  # row positions 0,...,n; interior j=1,...,n-1. neighbors include all required positions.
  profiles=[tuple([s]+[s+sum(bits[:k]) for k in range(1,n+1)]) for s in range(3) for bits in product((0,1),repeat=n)]
  for A in profiles:
    for B in profiles:
      L=[max(A[j-1],B[j]) for j in range(1,n)]
      U=[min(A[j],B[j+1]) for j in range(1,n)]
      if any(l>u for l,u in zip(L,U)):continue
      for hl in range(3):
       for hr in range(hl,hl+n+1):
        l=[max(L[j-1],hl,hr-(n-j)) for j in range(1,n)]
        u=[min(U[j-1],hl+j,hr) for j in range(1,n)]
        if any(a>b for a,b in zip(l,u)):continue
        vals=[]
        for c in product(*[range(a,b+1) for a,b in zip(l,u)]):
          row=(hl,)+c+(hr,)
          if all(b-a in (0,1) for a,b in zip(row,row[1:])):vals.append(c)
        if not vals: continue
        assert tuple(l) in vals and tuple(u) in vals
        free=[a for a,b in zip(l,u) if a<b]
        assert all(a<b for a,b in zip(free,free[1:])) and len(free)<=hr-hl
        assert 2*sum(sum(v) for v in vals)==len(vals)*(sum(l)+sum(u))
        S=[sum(v) for v in vals]
        var=Fraction(sum(x*x for x in S),len(S))-Fraction(sum(S),len(S))**2
        assert 4*var<=(hr-hl)**2
        ncase+=1
print('PASS',ncase,'feasible pinned rows; free count, exact means and variance bound')
