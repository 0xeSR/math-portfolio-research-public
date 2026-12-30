# find explicit expansions F_w = sum c * prod(x_p+u_k) * S_tau(x;-u), c positive integers, only true rates p+k<=n first; verify exactly
import sys, itertools, numpy as np, flint, time
sys.path.insert(0,'.')
from base import moves,data,Fw
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csc_matrix
def setup(n,N):
    names=['x%d'%i for i in range(1,N)]+['u%d'%i for i in range(1,N)]
    ctx=flint.fmpz_mpoly_ctx.get(names,'lex'); g=ctx.gens(); return ctx,g[:N-1],g[N-1:]
def schuberts(N,ctx,x,u,maxlen):
    # double Schubert S_tau(x;-u), tau in S_N, via divided differences from the longest element
    top=ctx.constant(1)
    for i in range(N-1):
        for j in range(N-1-i): top=top*(x[i]+u[j])
    w0=tuple(range(N,0,-1)); S={w0:top}; todo=[w0]
    def dd(f,i):
        # (f - s_i f)/(x_i-x_{i+1}) , 0-based i ; x_{N} is absent => variable 0
        dct=f.to_dict(); out={}
        for e,c in dct.items():
            a=e[i]; b=e[i+1] if i+1<N-1 else 0
            if i+1>=N-1 and False: pass
            if a==b: continue
            lo,hi,sg=(b,a,1) if a>b else (a,b,-1)
            for t in range(hi-lo):
                ee=list(e); ee[i]=hi-1-t
                if i+1<N-1: ee[i+1]=lo+t
                elif lo+t>0: continue
                ee=tuple(ee); out[ee]=out.get(ee,0)+sg*c
        return ctx.from_dict({k:v for k,v in out.items() if v})
    # to avoid the missing variable problem work in S_N with x_N allowed only through positions i<=N-2
    while todo:
        t=todo.pop()
        for i in range(N-1):
            if t[i]>t[i+1]:
                q=list(t); q[i],q[i+1]=q[i+1],q[i]; q=tuple(q)
                if q not in S:
                    S[q]=dd(S[t],i); todo.append(q)
    return S
inv=lambda t:sum(1 for a in range(len(t)) for b in range(a+1,len(t)) if t[a]>t[b])
def solve(n,N,w,r,S,ctx,x,u,emax,rates):
    F0,c0=Fw(r,n); D=F0.to_dict()
    F=ctx.from_dict({tuple(list(e[:n-1])+[0]*(N-n)+list(e[n-1:2*n-2])+[0]*(N-n)):c for e,c in D.items()}); deg=sum(r)
    # quick single product test is left to the solver
    cols=[]
    for e in range(0,min(emax,deg)+1):
        Ls=[]
        for cmb in itertools.combinations_with_replacement(range(len(rates)),e):
            L=ctx.constant(1)
            for a in cmb: L=L*(x[rates[a][0]-1]+u[rates[a][1]-1])
            Ls.append((cmb,L))
        fs={k for k in F.to_dict()}
        for t,l in S['len'].get(deg-e,{}).items():
            for cmb,L in Ls:
                P=L*l
                dd=P.to_dict()
                if all(k in fs for k in dd): cols.append((e,t,cmb,dd))
        if not cols: continue
        idx={k:i for i,k in enumerate(F.to_dict())}; b=np.array([int(v) for v in F.to_dict().values()],float)
        R=[];C=[];V=[]
        for j,c in enumerate(cols):
            for k,v in c[3].items(): R.append(idx[k]);C.append(j);V.append(int(v))
        A=csc_matrix((V,(R,C)),shape=(len(idx),len(cols)))
        res=milp(c=np.array([1+3*c[0] for c in cols],float),constraints=LinearConstraint(A,b,b),integrality=np.ones(len(cols)),bounds=Bounds(0,np.inf),options=dict(time_limit=25))
        if res.x is not None:
            sol=[(int(round(v)),cols[j]) for j,v in enumerate(res.x) if v>.5]
            tot=ctx.from_dict({})
            for m,c in sol: tot=tot+m*ctx.from_dict(c[3])
            assert tot==F
            return e,[(m,c[1],[rates[a] for a in c[2]]) for m,c in sol]
    return None
if __name__=='__main__':
    n=int(sys.argv[1]); N=int(sys.argv[2]); emax=int(sys.argv[3]); ctx,x,u=setup(n,N); S0=schuberts(N,ctx,x,u,99); S={'len':{}}
    for t,l in S0.items(): S['len'].setdefault(inv(t),{})[t]=l
    rates=[(p,k) for p in range(1,n) for k in range(1,n) if p+k<=n]
    part=[int(a) for a in sys.argv[4].split('/')] if len(sys.argv)>4 else [0,1]
    cnt=0; bad=[]
    for q,ms in enumerate(itertools.product(*[range(0,n-t) for t in range(1,n-1)])):
        if q%part[1]!=part[0]: continue
        w,r,h=moves(ms,n)
        if not r: continue
        z=solve(n,N,w,r,S,ctx,x,u,emax,rates); cnt+=1
        nm=''.join(map(str,w))
        if z is None: bad.append(nm); print(nm,'r',r,'NOT FOUND up to',emax,'linear factors',flush=True)
        else: print(nm,'factors',z[0],' + '.join(('%d '%m if m>1 else '')+''.join('(x%d+u%d)'%a for a in L)+' S'+''.join(map(str,t)) for m,t,L in z[1]),flush=True)
    print('done',n,cnt,'missing',bad)
