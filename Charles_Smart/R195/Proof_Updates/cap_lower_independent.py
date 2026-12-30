#!/usr/bin/env python3
"""Independent all-integer replay of the exact planar stationary-cap quadrature."""
from math import factorial,isqrt,gcd
N=1500
S=10**16
J=11*N//10
f15=factorial(15)
den_exp=N**30*f15
E=[]
for j in range(J+1):
    num=sum((-1)**k*j**(2*k)*N**(30-2*k)*(f15//factorial(k)) for k in range(16))
    assert num>0
    E.append(S*num//den_exp)
A=0
for i in range(1,N//2):
    q0=i*(N-i);q1=(i+1)*(N-i-1)
    base=isqrt(S*S*2000*q0//(679*N*N))
    denpos=6859*1000*N*q1
    for j in range(1,J+1):
        if 128*679*j*j>361*1000*q0:break
        pos= S*4*256*679*(j-1)**3//denpos
        neg=(S*24*j+19*N-1)//(19*N)
        A+=max(0,base+pos-neg)*E[j]//S
num=12*S*N*N+38*A
den=19*S*N*N
g=gcd(num,den)
num//=g;den//=g
assert (num,den)==(35556986352785638450619,42750000000000000000000)
assert num*1371800>den*1140041
print(f"Independent integer replay: {num}/{den} > 1140041/1371800; PASS")
