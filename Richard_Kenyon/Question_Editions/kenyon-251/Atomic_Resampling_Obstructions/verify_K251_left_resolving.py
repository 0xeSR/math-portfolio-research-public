from fractions import Fraction as F
from itertools import product
v=[F(5,4),F(5,3),F(17,8),F(13,5),F(37,12),F(2573,120)]
def obs(a,b,c):
    a,b,c=v[a],v[b],v[c]
    return (c+a*b)**2/((a*a-1)*(b*b-1))
keys={(i,obs(i,j,k)) for i,j,k in product(range(6),repeat=3)}
assert len(keys)==216
assert obs(0,1,2)==obs(3,4,5)==F(10201,576)
print("216/216 ordered keys distinct; disjoint-pair collision exact.")
