"""general: alphabet given as list of signs; stats: ides+ : [+]*k ; ides- : [-]*k ; ipk : [-,+]*k ; ilpk: [+]+[-,+]*k
patterns by step sequence; mono: 'mono m' increasing; 'dec m' decreasing; tr m; tl m = 12..(m-2)m(m-1); ch m a"""
import sys
from flint import fmpz_series,ctx
from math import sqrt,log,comb
def al(st,k):
    return [1]*k if st=="ides+" else [-1]*k if st=="ides-" else [-1,1]*k if st=="ipk" else [1]+[-1,1]*k
def up(cur,a):   # y after x, position order = increasing: x<y or x=y '+'
    o=[];S=0
    for c,s in zip(cur,a): o.append(S+(c if s>0 else 0)); S+=c
    return o
def updesc(cur,a): # next larger letter y, but at an inverted position: x<y or x=y '-'
    o=[];S=0
    for c,s in zip(cur,a): o.append(S+(c if s<0 else 0)); S+=c
    return o
def D(spec,st,k,N):
    a=al(st,k) if not(spec[0]=="tl" and st=="ipk") else [1,-1]*k; n=len(a); d=[0]*(N+1); d[0]=1
    ty,m=("tr" if spec[0]=="tl" and st=="ipk" else spec[0]),spec[1]
    if n==0: return d
    if ty in("mono","dec"):
        step=up if ty=="mono" else updesc
        cur=[1]*n; L=1; h=[1]
        while L<=N: h.append(sum(cur)); cur=step(cur,a); L+=1
        for l in range(N+1):
            if l%m==0: d[l]+=h[l] if l else 0
            elif l%m==1: d[l]-=h[l]
        return d
    d[1]-=n
    if ty=="tr":   # 2 1 3 .. m
        cur=[1]*n; low=updesc([1]*n,a); L=1; j=0
        while L+m-1<=N:
            cur=[c*l for c,l in zip(cur,low)]
            for _ in range(m-2): cur=up(cur,a)
            L+=m-1; j+=1; d[L]-=(-1)**j*sum(cur)
            if not any(cur): break
        return d
    if ty=="tl":   # 1 2 .. m-2 m m-1 : last letter = second largest value; the letter m above it
        hi=[0]*n;S=0      # number of letters y with position before x, y>x (or = '-')
        for i in range(n-1,-1,-1): hi[i]=S+(1 if a[i]<0 else 0); S+=1
        cur=[1]*n; L=1; j=0
        while L+m-1<=N:
            for _ in range(m-2): cur=up(cur,a)
            cur=[c*l for c,l in zip(cur,hi)]
            L+=m-1; j+=1; d[L]-=(-1)**j*sum(cur)
            if not any(cur): break
        return d
    if ty=="ch":   # transfer along the chain; clusters by list of inverted steps: count depends on (j,L) only
        A=spec[2]; ov=min(A,m-A); c={(1,m):1}; allc={}
        while c:
            for q,v in c.items(): allc[q]=v
            e={}
            for (jj,L),v in c.items():
                for i in range(1,ov+1):
                    if L+m-i<=N: e[jj+1,L+m-i]=e.get((jj+1,L+m-i),0)+v
            c=e
        # chains with j inverted steps: put them first: T[j] after j (inverted,normal) pairs
        cur=up([1]*n,a); jm=max(q[0] for q in allc) if allc else 0; byj={}
        for (j,L),v in allc.items(): byj.setdefault(j,{})[L]=v
        for j in range(1,jm+1):
            cur=up(updesc(cur,a),a)
            c2=cur; L=2*j+2
            top=max(byj[j])
            while L<=top:
                if L in byj[j]: d[L]-=(-1)**j*byj[j][L]*sum(c2)
                c2=up(c2,a); L+=1
            if not any(cur): break
        return d
def lg(x):
    x=int(x); return log(x) if x>0 else float('nan') if x<0 else -float('inf')
def series(spec,st,k,N):
    ctx.cap=N+1; return 1/fmpz_series(D(spec,st,k,N),N+1)
if __name__=="__main__":
    N=int(sys.argv[1]); 
    for sp in sys.argv[3:]:
        q=sp.split(":"); spec=(q[0],)+tuple(map(int,q[1:]))
        for st in sys.argv[2].split(","):
            K=int(sqrt(N))+2; V={k:series(spec,st,k,N) for k in range(0 if st=="ilpk" else 1,K+2)}
            print("##",sp,st,"small:",[int(V[k][4]) for k in list(V)[:4]])
            for n in [x for x in (10,20,30,50,80,120,200,300,500,800,1200) if x<=N]:
                L={k:lg(V[k][n]) for k in V if k<=sqrt(n)+3}
                r={k:2*L[k]-L[k-1]-L[k+1] for k in L if k-1 in L and k+1 in L}
                sh=0.5 if st=="ilpk" else 0; top=[k for k in r if r[k]>log(4)]
                print(n,"L",[round(L[k],2) for k in list(L)[:3]],"r:"," ".join(f"{k}:{r[k]:.2f}" for k in list(r)[:7]),"| max k>4:",max(top) if top else None,"%.2f"%((max(top)+sh)/sqrt(n) if top else 0),"bad below:",[k for k in r if top and k<max(top) and not r[k]>log(4)])
