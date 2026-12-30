"""Direct test of the theorem on the variety M_w: number of points of M_w in a random affine subspace of complementary dimension,
over F_p, computed as the length of a module, compared with F_w at x_p = 1, u_k = 0 (both should be the degree of M_w).
usage: python3 degree_many.py state[,state,...] seed [time limit in seconds]      (needs numpy)"""
import sys, itertools, time, random
import numpy as np
P=32003
def moves_of(w):                       # types r_1>=...>=r_m of the moves from 12...n to w
    n=len(w); w=list(w); r=[]
    for t in range(1,n-1):             # undo the moves of type t : letter after 1..t goes back to the end, until t+1 follows t
        c=[]
        while w[t]!=t+1: c.append(t); w.append(w.pop(t))
        r=c+r
    assert w==sorted(w); return r
def data(w):
    n=len(w); r=moves_of(w); m=len(r); b=[n-1-x for x in r]
    lam=[sum(1 for i in range(1,m+1) if i+b[i-1]<j) for j in range(1,m+1)]; d=[j-1-lam[j-1] for j in range(1,m+1)]; q=[n-1-x for x in d]
    return n,r,m,b,lam,d,q
def value(w):                          # F_w(1,0) from the coefficient formula
    n,r,m,b,lam,d,q=data(w); from math import comb
    T={(0,)*m:1}
    for j in range(m):
        for i in range(lam[j],j):
            N={}
            for e,c in T.items():
                for k,s in ((j,1),(i,-1)): f=list(e); f[k]+=1; f=tuple(f); N[f]=N.get(f,0)+s*c
            T=N
    t=0
    for e,c in T.items():
        z=c
        for j in range(m): k=b[j]-e[j]; z*=comb(q[j],k) if k>=0 else 0
        t+=z
    return t
def padd(a,b,c=1):
    for e,v in b.items():
        x=(a.get(e,0)+c*v)%P
        if x: a[e]=x
        else: a.pop(e,None)
    return a
def rank_reduce(M):
    M=M%P; r=0; rows,cols=M.shape; piv=[]
    for c in range(cols):
        if r==rows: break
        nz=np.nonzero(M[r:,c])[0]
        if len(nz)==0: continue
        k=r+nz[0]
        if k!=r: M[[r,k]]=M[[k,r]]
        M[r,c:]=M[r,c:]*pow(int(M[r,c]),P-2,P)%P
        idx=r+1+np.nonzero(M[r+1:,c])[0]
        if len(idx): M[idx,c:]=(M[idx,c:]-np.outer(M[idx,c],M[r,c:]))%P
        piv.append(c); r+=1
    return piv
def main(w,seed,limit):
    t0=time.time(); random.seed(seed); n,r,m,b,lam,d,q=data(w); ns=sum(b[j]-d[j] for j in range(m)); zero=(0,)*ns; deg=sum(r); rnd=lambda:random.randrange(1,P)
    # vectors v_1..v_m of the flag in a chart ; a vector is a dict (i,k)->polynomial, meaning z^i e_k
    # chart: W_j = W_(j-1) + <v_j>, v_j = pivot + sum of parameters times the generators e_1..e_(b_j+1), z v_1..z v_(lambda_j)
    # that are not pivots so far. The vectors v_j are then linearly independent for all values of the parameters.
    V=[]; piv=[]; s=0
    for j in range(m):
        gens=[('z',a) for a in range(lam[j])]+[('e',k) for k in range(b[j]+1,0,-1)]; G=[g for g in gens if g not in piv]
        assert len(G)==b[j]-d[j]+1
        vec=lambda g: {(0,g[1]):{zero:1}} if g[0]=='e' else {(i+1,k):pol for (i,k),pol in V[g[1]].items()}
        v={}
        for a,g in enumerate(G):
            for c,pol in vec(g).items():
                q2=pol if a==0 else {tuple(x+(y==s+a-1) for y,x in enumerate(e)):z for e,z in pol.items()}
                v[c]=padd(dict(v.get(c,{})),q2)
        piv.append(G[0]); s+=len(G)-1; V.append({c:p for c,p in v.items() if p})
    # equations phi_p(v_j)=0 for p<=q_j, phi = A_0+sum t_i A_i random : rows in F[s]^(deg+1)
    A={}; eqs=[]
    for j in range(m):
        for p in range(1,q[j]+1):
            row=[{} for _ in range(deg+1)]
            for c,pol in V[j].items():
                for i in range(deg+1): padd(row[i],pol,A.setdefault((p,c,i),rnd()))
            eqs.append(row)
    dmax=max(sum(e) for row in eqs for pol in row for e in pol); out=[]
    # length of F[s]^(deg+1)/(rows) from truncated spans : order columns by decreasing degree, so leading terms are of top degree
    for D in range(dmax,40):
        mons=[e for e in itertools.product(range(D+1),repeat=ns) if sum(e)<=D]; mons.sort(key=lambda e:(-sum(e),e)); ix={(e,i):a*(deg+1)+i for a,e in enumerate(mons) for i in range(deg+1)}
        R=[]
        for row in eqs:
            dr=max(sum(e) for pol in row for e in pol)
            for mu in mons:
                if sum(mu)+dr<=D:
                    v=np.zeros(len(ix),dtype=np.int64)
                    for i,pol in enumerate(row):
                        for e,c in pol.items(): v[ix[tuple(x+y for x,y in zip(e,mu)),i]]=c
                    R.append(v)
        if len(R)*len(ix)>1.6e8: return 'too large for this program'
        piv=set(rank_reduce(np.array(R))); nl=[sum(1 for (e,i),a in ix.items() if sum(e)<=k and a not in piv) for k in range(1,D+1)]
        out=nl[:4]
        st=[nl[k] for k in range(len(nl)-3) if nl[k]==nl[k+1]==nl[k+2]]     # the count of standard monomials has become constant
        if st: return st[0]
        if time.time()-t0>limit: break
    return 'undecided in the time limit'
if __name__=='__main__':
    seed=int(sys.argv[2])
    for name in sys.argv[1].split(','):
        w=tuple(map(int,name)); got=main(w,seed,float(sys.argv[3]) if len(sys.argv)>3 else 60); f=value(w)
        print(name,'F_w(1,0) = %d'%f,'points on the variety:',got,'' if isinstance(got,str) else 'OK' if got==f else 'MISMATCH',flush=True)
