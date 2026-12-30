"""Exact check of the integer octagon (Questions 4.2 and 4.3 of arXiv 2409.09465)."""
from fractions import Fraction as F
import itertools,math
from nice42 import make,E,cr,d2,convex
p,q=make(F(7),F(6),F(-5),F(2),F(3),F(12,13),F(5,13),1,1)
P={i:(int(52*p[i][0]),int(52*p[i][1])) for i in p};Q={i:(int(52*q[i][0]),int(52*q[i][1])) for i in q}
assert all(52*p[i][c]==P[i][c] and 52*q[i][c]==Q[i][c] for i in p for c in(0,1))
print("P",P);print("Q",Q)
s=cr(P,1,2,3);print("strictly convex in the order 1..8:",all(cr(P,i,j,k)*s>0 for i,j,k in itertools.combinations(range(1,9),3)),"smallest |orientation|",min(abs(cr(P,i,j,k)) for i,j,k in itertools.combinations(range(1,9),3)))
for e in E:print("bar",e,d2(P,*e),d2(Q,*e),"OK" if d2(P,*e)==d2(Q,*e) else "BAD")
for i,j in itertools.combinations(range(1,9),2):
    if (i,j) not in E and (j,i) not in E:print("nonbar",i,j,d2(P,i,j),d2(Q,i,j))
# PSD stress of G+15 and of G+37: rational, rank 5 => universally rigid
import sympy as sp
def stress(extra):
    ed=E+[extra];M=sp.zeros(16,len(ed))
    for k,(i,j) in enumerate(ed):
        for c in(0,1):M[2*(i-1)+c,k]=P[i][c]-P[j][c];M[2*(j-1)+c,k]=P[j][c]-P[i][c]
    N=M.nullspace();return ed,N
def omega(ed,w):
    O=sp.zeros(8,8)
    for x,(i,j) in zip(w,ed):O[i-1,j-1]-=x;O[j-1,i-1]-=x;O[i-1,i-1]+=x;O[j-1,j-1]+=x
    return O
import numpy as np
from scipy.optimize import minimize
for extra in((1,5),(3,7)):
    ed,N=stress(extra);print("stress dimension of G+%s:"%(extra,),len(N))
    Os=[omega(ed,v/max(abs(t) for t in v)) for v in N];On=[np.array(o.tolist(),float) for o in Os]
    A=np.c_[np.ones(8),[P[i][0]/300 for i in range(1,9)],[P[i][1]/300 for i in range(1,9)]];Z=np.linalg.svd(A.T)[2][3:].T
    f=lambda t:-np.linalg.eigvalsh(Z.T@(np.cos(t[0])*On[0]+np.sin(t[0])*On[1])@Z)[0]
    r=min((minimize(f,[a],method='Nelder-Mead') for a in np.linspace(0,6.2,12)),key=lambda r:r.fun);c=[sp.Rational(int(round(1000*x)),1000) for x in(np.cos(r.x[0]),np.sin(r.x[0]))]
    O=c[0]*Os[0]+c[1]*Os[1];B=O[2:7,2:7]  # 5x5 principal block
    print("   smallest eigenvalue on the quotient %.4f"%-r.fun,"exact rank",O.rank(),"leading minors positive:",all(B[:k,:k].det()>0 for k in range(1,6)),"weights",c)
