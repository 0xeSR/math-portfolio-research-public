import itertools, sys
from functools import lru_cache
from collections import Counter, defaultdict
def moves(ms,n):   # ms=(m_1..m_{n-2})
    w=list(range(1,n+1)); r=[];h=[]
    for t in range(n-2,0,-1):
        for _ in range(ms[t-1]):
            e=w.pop(); w.insert(t,e); r.append(t); h.append(e)
    return tuple(w),r,h
def data(r,n):
    m=len(r); b=[n-1-x for x in r]; I=[[i for i in range(j) if j<=i+b[i]] for j in range(m)]   # 0-based: j<=i+b_i same relation
    d=[len(x) for x in I]; lam=[j-d[j] for j in range(m)]
    return b,I,d,lam
# exact F_w as polynomial in x,u : iterate divided differences by localisation-free Leibniz using polynomial arithmetic in python-flint
import flint
def ring(n,m):
    names=['x%d'%i for i in range(1,n)]+['u%d'%i for i in range(1,n)]+['z%d'%i for i in range(1,m+1)]
    return flint.fmpz_mpoly_ctx.get(names,'lex')
def Fw(r,n):
    b,I,d,lam=data(r,n); m=len(r); ctx=ring(n,m); g=ctx.gens(); x=g[:n-1]; u=g[n-1:2*n-2]; z=g[2*n-2:]
    # complete homogeneous h_e(u_1..u_N)
    H={}
    def hh(e,N):
        if e<0: return ctx.from_dict({})
        if e==0: return ctx.constant(1)
        if N==0: return ctx.from_dict({})
        if (e,N) not in H: H[e,N]=hh(e,N-1)+u[N-1]*hh(e-1,N)
        return H[e,N]
    P=ctx.constant(1)
    for j in range(m-1,-1,-1):
        for i in I[j]: P=P*(z[j]-z[i])
        for p in range(n-1-d[j]): P=P*(x[p]+z[j])
        # apply R_j : z_j^e -> h_{e-b_j}(u_1..u_{b_j+1})
        co=defaultdict(dict); pos=2*n-2+j
        for ex,c in P.to_dict().items():
            e=ex[pos]; ex=list(ex); ex[pos]=0; co[e][tuple(ex)]=c
        Q=ctx.from_dict({})
        for e,dd in co.items():
            if e>=b[j]: Q=Q+ctx.from_dict(dd)*hh(e-b[j],b[j]+1)
        P=Q
    return P,ctx
def ssyt_count(r,N):
    # rows r_1>=...; row j entries <=N_j weakly inc, columns strict
    @lru_cache(None)
    def f(j,prev):
        if j==len(r): return 1
        t=0
        def rec(s,row):
            nonlocal t
            if s==r[j]: t+=f(j+1,tuple(row)); return
            lo=max(row[-1] if row else 1, (prev[s]+1) if j else 1)
            for v in range(lo,N[j]+1): rec(s+1,row+[v])
        rec(0,[]); return t
    return f(0,())
if __name__=='__main__':
    for n in (4,5):
        for ms in itertools.product(*[range(0,n-t) for t in range(1,n-1)]):
            w,r,h=moves(ms,n); b,I,d,lam=data(r,n); N=[b[j]+1+lam[j] for j in range(len(r))]
            P,ctx=Fw(r,n); val=sum(c for e,c in P.to_dict().items() if not any(e[n-1:2*n-2]))
            print(''.join(map(str,w)),'r',r,'d',d,'N',N,'F(1,0)=',val,'#T',ssyt_count(r,N),'' if val==ssyt_count(r,N) else '  <-- differs')
