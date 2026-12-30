"""Independent check: for every pattern and statistic count the permutations avoiding the pattern by the statistic of the inverse (brute force),
turn them into p_n(k) with the generating functions (P-partitions), and compare with 1/D from families.py"""
import itertools
from math import comb
from fractions import Fraction as Fr
from families import betas
def pat(ty,m,a):
    s=list(range(1,m+1))
    if ty=="dec": return s[::-1]
    if ty=="tr": a=1
    if ty=="tl": a=m-1
    if ty!="mono": s[a-1],s[a]=s[a],s[a-1]
    return s
def stats(n,sig):
    m=len(sig); key=lambda v:tuple(sorted(range(m),key=lambda i:v[i])); ks=key(sig); R={"ides":{},"ipk":{},"ilpk":{}}
    for p in itertools.permutations(range(1,n+1)):
        if any(key(p[s:s+m])==ks for s in range(n-m+1)): continue
        q=[0]*n
        for i,v in enumerate(p): q[v-1]=i
        d=sum(q[i]>q[i+1] for i in range(n-1)); pk=sum(q[i-1]<q[i]>q[i+1] for i in range(1,n-1)); lp=pk+(n>1 and q[0]>q[1])
        for s,v in(("ides",d),("ipk",pk),("ilpk",lp)): R[s][v]=R[s].get(v,0)+1
    return R
def val(st,C,n,k):       # coefficient of t^k
    t=0
    for d,v in C.items():
        if st=="ides": t+=v*(comb(k-1-d+n,n) if k-1-d>=0 else 0)
        else:
            b=1 if st=="ipk" else 0; f=4**(d+b)//(2 if b else 1); ex=n-b-2*d if b==0 else n-1-2*d
            t+=v*f*sum(comb(ex,i)*comb(k-d-b-i+n,n) for i in range(ex+1) if k-d-b-i>=0)
    return t
N=0
for c in [("mono",3,0),("mono",4,0),("mono",5,0),("dec",3,0),("dec",4,0),("ch",5,2),("ch",5,3),("ch",6,2),("ch",6,3),("ch",6,4),("tr",3,0),("tr",4,0),("tr",5,0),("tl",3,0),("tl",4,0),("tl",5,0)]:
    A={n:stats(n,pat(*c)) for n in range(1,9)}
    for st in("ides","ipk","ilpk"):
        cc=("tr",)+c[1:] if c[0]=="tl" and st!="ipk" else c
        b=betas(cc+(st,),8)
        for k in range(1,6):
            h=1 if st=="ides" else 2; x=Fr(k) if st!="ilpk" else Fr(2*k+1,2)
            P=[Fr(1)]
            for n in range(1,9):
                P.append(x*P[-1]+sum(sum(v/x**i for i,v in enumerate(b[l]))*x**l*P[n-l] for l in b if l<=n))
                assert P[n]*h**n==val(st,A[n][st],n,k),(c,st,n,k); N+=1
print("all",N,"values agree with brute force over permutations, n<=8")
