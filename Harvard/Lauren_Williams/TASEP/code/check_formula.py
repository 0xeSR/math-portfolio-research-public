# (A) check that psi_w = eta_w * F_w (F_w from the iterated coefficient formula) is stationary for the TASEP, n=4,5,6 at random integer points (exact)
import itertools, random
from fractions import Fraction as Q
from base import moves,data
def Fnum(r,n,x,u):
    # exact numeric evaluation: iterated divided differences by localisation (distinct u's)
    b,I,d,lam=data(r,n); m=len(r)
    def rec(j,ks):
        if j==m: return Q(1)
        t=Q(0)
        used={ks[i] for i in I[j]}
        nodes=[k for k in range(b[j]+1) if k not in used]
        for k in nodes:
            v=Q(1)
            for p in range(n-1-d[j]): v*=x[p]+u[k]
            for l in nodes:
                if l!=k: v/=u[k]-u[l]
            t+=v*rec(j+1,ks+[k])
        return t
    return rec(0,[])
def eta(w,n,x,v):
    e=Q(1); pos={a:i for i,a in enumerate(w)}
    for r in range(1,n-1):
        i=(pos[r+1]+1)%n
        while w[i]!=r:
            if w[i]>r+1:
                for p in range(1,r+1): e*=x[p-1]+v[w[i]]
            i=(i+1)%n
    return e
if __name__=='__main__':
    for n in (4,5,6):
        random.seed(n); x=[Q(random.randint(1,50)) for _ in range(n-1)]; u=[Q(a) for a in random.sample(range(1,60),n-1)]; v={h:u[n-h] for h in range(2,n+1)}
        psi={}
        for ms in itertools.product(*[range(0,n-t) for t in range(1,n-1)]):
            w,r,h=moves(ms,n); psi[w]=eta(w,n,x,v)*Fnum(r,n,x,u)
        rot=lambda w:w[w.index(1):]+w[:w.index(1)]
        bal={w:Q(0) for w in psi}
        for w in psi:
            for i in range(n):
                p,h=w[i],w[(i+1)%n]
                if p<h:
                    y=list(w); y[i],y[(i+1)%n]=h,p; rate=x[p-1]+v[h]
                    bal[w]-=rate*psi[w]; bal[rot(tuple(y))]+=rate*psi[w]
        print('n',n,'states',len(psi),'stationary exactly:',all(z==0 for z in bal.values()),'all positive:',all(z>0 for z in psi.values()))
