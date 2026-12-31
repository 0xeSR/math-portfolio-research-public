from fractions import Fraction
from itertools import combinations, product
from functools import lru_cache
from math import factorial, prod
Q=Fraction(2,3)
@lru_cache(None)
def rec(v,weighted):
    if len(v)<=1:return Fraction(1)
    return sum(rec(s,weighted)*(Q**(-sum(s)) if weighted else 1)
               for s in product(*(range(v[i+1],v[i]+1) for i in range(len(v)-1))))
def D(n):return prod(factorial(i) for i in range(n))
count=0
for m in range(1,6):
    for x in combinations(range(-3,5),m):
        v=tuple(s+j for j,s in enumerate(reversed(x),1))
        runs=[]
        for s in x:
            if runs and s==runs[-1][1]:runs[-1]=(runs[-1][0],s+1)
            else:runs.append((s,s+1))
        b=Fraction(prod(D(B-A) for A,B in runs),D(m))
        for i,(A,B) in enumerate(runs):
            for C,E in runs[i+1:]:b*=Fraction(D(E-A)*D(C-B),D(E-B)*D(C-A))
        assert rec(v,False)==b
        w=Q**((1-m)*sum(v))
        for i in range(m):
            for j in range(i+1,m):w*=(Q**x[i]-Q**x[j])/(Q**(-m+i)-Q**(-m+j))
        assert rec(v,True)==w
        count+=1
print(count,'exact count and weighted checks PASS')
