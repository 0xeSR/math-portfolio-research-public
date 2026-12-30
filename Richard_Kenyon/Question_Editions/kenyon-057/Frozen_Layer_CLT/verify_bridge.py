from fractions import Fraction
from itertools import combinations
for m in range(1,7):
    for l in range(1,7):
        vals=[sum(x-i for i,x in enumerate(p)) for p in combinations(range(m+l),m)]
        avg=Fraction(sum(vals),len(vals))
        var=sum((x-avg)**2 for x in vals)/len(vals)
        assert var==Fraction(m*l*(m+l+1),12), (m,l,var)
print('36 exact rectangular bridge variance enumerations passed')
