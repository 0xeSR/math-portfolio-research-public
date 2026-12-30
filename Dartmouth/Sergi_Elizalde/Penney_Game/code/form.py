import subprocess,sys
from math import comb
cat=lambda i: comb(2*i,i)//(i+1)
dig=lambda x: str(x) if x<10 else chr(ord('a')+x-10)
S=lambda A:''.join(dig(x) for x in A)
def shuffle(m): 
    w=[]
    for i in range(1,m): w+= [i,m+i]
    return w+[m]
def run(k,J,A):
    out=subprocess.run(['./cl',str(k),str(J),S(A)],capture_output=True,text=True).stdout.split('\n')
    d={}
    for l in out:
        if not l.strip(): continue
        t=l.split(); i=t.index('|'); d[t[0]]=([int(z) for z in t[4:i]],[int(z) for z in t[i+3:]])
    return d
# family (a): A=2..k 1
bad=0
for k in (5,6,7,8,9):
    J=min(k-1,6); A=list(range(2,k+1))+[1]; d=run(k,J,A)
    for b in range(1,k+1):
        B=[b]+[x for x in range(1,k+1) if x!=b]
        a,bb=d[S(B)]
        def pred(j):
            if b==1: return 2 if j==1 else 0
            if b==k: return j*j
            return j if j<b else j+1
        L=min(J,k-3); pa=[pred(j) for j in range(1,L+1)]; pb=[(1 if (b==1 and j==1) else 0) for j in range(1,L+1)]
        ok=pa==a[:L] and pb==bb[:L]; bad+=not ok
        if not ok or k==6: print('a',k,b,ok,a,bb,pa,pb)
# family (b)
from itertools import permutations
def ext(i,s):  # H1<..<Hi, L'1<..<L'_{i+1}, L'_t>H_t ; insert b with H_s<b<H_{s+1}: number of orders
    n=0
    for c in range(1<<(2*i+1)):
        w=[(c>>t)&1 for t in range(2*i+1)]  # 1=H
        if sum(w)!=i: continue
        h=l=0; ok=True; gaps=0
        pos=[[],[]]
        for t,x in enumerate(w): pos[x].append(t)
        if all(pos[0][t]>pos[1][t] for t in range(i)):
            lo=pos[1][s-1]+1 if s>=1 else 0; hi=pos[1][s] if s<i else 2*i+1
            n+=hi-lo+1
    return n
for m in (4,5,6,7):
    k=2*m-1; J=7 if m<6 else 6; A=shuffle(m); d=run(k,J,A)
    for b in range(1,k+1):
        h=[x if x<m else x-1 for x in A[:-1]]; B=[b]+[x+(x>=b) for x in h]
        if B==A: continue
        a,bb=d[S(B)]
        def pred(j):
            if b==m:
                if j%2==0: return 0
                i=(j-1)//2; return cat(i) if i else 2
            if j%2==0: i=j//2; return cat(i-1) if i>1 else 2
            i=(j-1)//2
            if b<m: return cat(i)
            s=b-m  # above H_1..H_s
            if s==m-1: return (i+1)*cat(i)
            return cat(i) if s>i else ext(i,s)
        L=min(J,k-3); pa=[pred(j) for j in range(1,L+1)]; pb=[(1 if (b==m and j==1) else 0) for j in range(1,L+1)]
        ok=pa==a[:L] and pb==bb[:L]; bad+=not ok
        if not ok or m==5: print('b',k,S(B),ok,a,bb,pa,pb)
print('mismatches',bad)
