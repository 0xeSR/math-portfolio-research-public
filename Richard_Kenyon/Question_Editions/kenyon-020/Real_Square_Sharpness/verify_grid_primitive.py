from itertools import combinations
from math import gcd, log2
from functools import reduce
from fractions import Fraction

def bareiss(A):
    n=len(A)
    if not n:return 1
    A=[row[:] for row in A]
    prev=1
    sign=1
    for k in range(n-1):
        if A[k][k]==0:
            j=next((j for j in range(k+1,n) if A[j][k]),None)
            if j is None:return 0
            A[k],A[j]=A[j],A[k]; sign=-sign
        pivot=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                x=A[i][j]*pivot-A[i][k]*A[k][j]
                q,r=divmod(x,prev)
                assert r==0
                A[i][j]=q
            A[i][k]=0
        prev=pivot
    return sign*A[-1][-1]

def lap(n):
    # ground 0, eliminate it from matrix
    V=n*n; A=[[0]*(V-1) for _ in range(V-1)]
    for i in range(n):
        for j in range(n):
            u=i*n+j
            for x,y in ((i+1,j),(i,j+1)):
                if x>=n or y>=n:continue
                v=x*n+y
                if u:A[u-1][u-1]+=1
                if v:A[v-1][v-1]+=1
                if u and v:A[u-1][v-1]-=1; A[v-1][u-1]-=1
    return A

def content(a):return reduce(gcd,a,0)
for n in range(2,8):
    A=lap(n); s=n-1;m=2*n*(n-1)
    f=[]
    for mask in range(1<<s):
        idx=[j for j in range(n*n-1) if not(j<s and mask>>j&1)]
        f.append(bareiss([[A[i][j] for j in idx] for i in idx]))
    assert content(f)==1
    T=f[0]; h=max(f)
    L=(16*m*m-1).bit_length(); N=1<<L
    # eliminate first surviving port each time; diagonal weights all positive
    weights=[]
    for r in range(s-1):
        U=f[0::2];V=f[1::2];old=max(f)
        for i in range(N,2*N):
            w=[N*u+i*v for u,v in zip(U,V)]
            c=content(w)
            if c<=N**3:
                f=[x//c for x in w]; weights.append(i)
                break
        else:raise AssertionError('no qualifying i')
        assert max(f)*N*N>=old and content(f)==1
    # Verify independently by determinant ratio after specializing all
    # but last port. Common N scalar on every entry cancels appropriately.
    B=[[N*x for x in row] for row in A]
    for j,i in enumerate(weights):B[j][j]+=i
    den=bareiss(B)
    idx=[j for j in range(n*n-1) if j!=s-1]
    num=N*bareiss([[B[i][j] for j in idx] for i in idx])
    assert Fraction(num,den)==Fraction(f[1],f[0])
    print(f'n={n}: m={m}, ports={s}, coeffs={1<<s}, gcd=1, tau_bits={T.bit_length()}, original_height_bits={h.bit_length()}, reduced_final_height_bits={max(f).bit_length()}, final_ratio_log2_per_original_edge={log2(max(f))/m:.6f}, chosen_i_minus_N={[i-N for i in weights]}')
print('PASS')
