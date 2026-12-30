# Special patterns for 9<=k<=25 and beyond: fast generation (prefix-closed), same rigorous bounds as ver.cpp, in independent Python code with exact integers/Fractions-free floats.
import sys
from math import comb, factorial
def st(w):
    s=sorted(w); d={v:i+1 for i,v in enumerate(s)}; return tuple(d[v] for v in w)
def N(X,Y,j):
    k=len(X); m=k-j; ov=X[j:]; 
    if st(ov)!=st(Y[:m]): return 0
    p=1; s=sorted(ov); t=sorted(Y[:m])
    from bisect import bisect
    u=[0]*(m+1); v=[0]*(m+1)
    for a in X[:j]: u[bisect(s,a)]+=1
    for a in Y[m:]: v[bisect(t,a)]+=1
    for a,b in zip(u,v): p*=comb(a+b,a)
    return p
def shiftclosed(k,s):
    """all A in S_k with st(A[s:])==st(A[:k-s]) ; prefix-closed so grow one letter at a time"""
    cur=[(1,)]
    for n in range(2,k+1):
        nx=[]
        for A in cur:
            for b in range(1,n+1):
                B=tuple(a+(a>=b) for a in A)+(b,)
                if n<=s or st(B[s:])==st(B[:n-s]): nx.append(B)
        cur=nx
    return cur
def rot(A): return (A[-1],)+A[:-1]
def unrot(R): return R[1:]+(R[0],)
def special(k):
    S1=set(shiftclosed(k,2))
    S3=set(unrot(R) for R in S1)
    S2=set(A for A in shiftclosed(k,3) if st(A[2:])==st(rot(A)[:k-2]))
    P=set()
    for b in range(1,k+1):
        A=tuple(i for i in range(1,k+1) if i!=b)+(b,); P.add(A); P.add(tuple(k+1-a for a in A))
    return S1,S2,S3,P
def near(A):
    k=len(A); h=st(A[:-1]); return [(b,)+tuple(a+(a>=b) for a in h) for b in range(1,k+1)]
def bounds(A):
    k=len(A); r=[1.0]
    for j in range(1,k): r.append(r[-1]/(k+j))
    q=2*(k-1)/factorial(k); e=q/(1-q); R=rot(A)
    naa=[0]+[N(A,A,j) for j in range(1,k)]; aa=sum(n*c for n,c in zip(naa[1:],r[1:]))
    def lu(B):  # (lower,upper) for k!K_B and k!K_A
        ba=sum(N(B,A,j)*r[j] for j in range(1,k)); ab=sum(N(A,B,j)*r[j] for j in range(1,k)); bb=sum(N(B,B,j)*r[j] for j in range(1,k))
        return (1-ab-bb-e*(1+ab+bb), 1-(N(A,B,1)+N(B,B,1))*r[1]+e*(1+ab+bb), 1-aa-ba-e*(1+aa+ba), 1-(naa[1]+N(B,A,1))*r[1]+e*(1+aa+ba))
    a,b,c,d=lu(R); lo=a/d; worst=0; wb=None
    for B in near(A):
        if B in(A,R): continue
        a,b,c,d=lu(B); o=b/c
        if o>worst: worst=o; wb=B
    s=aa+sum(comb(2*j,j)*r[j] for j in range(2,k)); t=2*sum(comb(2*j,j)*r[j] for j in range(1,k))
    far=(1+e*(1+t))/(1-s-e*(1+s))
    return lo,worst,far,wb
if __name__=="__main__":
    for k in range(int(sys.argv[1]),int(sys.argv[2])+1):
        S1,S2,S3,P=special(k); S=S1|S2|S3|P; ex=[];w=(9,)
        for A in S:
            R=rot(A)
            if N(R,R,1) or N(A,R,1): ex.append(A); continue
            lo,ne,fa,_=bounds(A); w=min(w,(lo/max(ne,fa),A))
        print(k,len(S1),len(S2),len(S3),"special",len(S),"exceptional",len(ex),"worst ratio %.6f"%w[0],w[1],flush=True)
