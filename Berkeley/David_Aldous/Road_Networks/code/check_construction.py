"""Check of the upper-bound construction: every pair is routed exactly as in the proof, every road used is checked to belong
to the network, the stretch is compared with 1+M^2 eps/2, and the total length is compared with n eps^(-3/4)."""
import numpy as np, math, sys
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0); M=32
def config(kind,n):
    L=math.sqrt(n)
    if kind=="uniform": P=rng.uniform(0,L,(n,2))
    elif kind=="clusters":
        c=rng.uniform(0,L,(max(2,n//60),2)); s=10**rng.uniform(-3,.7,len(c)); k=rng.integers(0,len(c),n); P=c[k]+rng.normal(size=(n,2))*s[k,None]
    elif kind=="two rows": x=rng.uniform(0,L,n); P=np.c_[x,np.where(rng.random(n)<.5,.1*L,.9*L)]
    elif kind=="lattice": m=int(L); g=np.arange(m)+.5; P=np.array([(a,b) for a in g for b in g])
    elif kind=="one cluster": P=np.r_[rng.uniform(0,L,(n//2,2)),L/2+rng.normal(size=(n-n//2,2))*1e-3*L]
    P=np.clip(P,0,L*(1-1e-12)); return np.unique(P,axis=0),L
def run(kind,n,eps,pairs):
    P,L=config(kind,n); n=len(P); a=eps**-.5; k=math.ceil(a); I=40; counts=[]; mem={}
    for i in range(I):   # counts of points in Q* (7x7 block) for cells of side L/2^i
        r=L/2**i; c=np.floor(P/r).astype(np.int64); d={}
        for q in map(tuple,c): d[q]=d.get(q,0)+1
        counts.append(d)
    def mQ(i,q):
        if (i,q) not in mem: d=counts[i]; mem[i,q]=sum(d.get((q[0]+u,q[1]+v),0) for u in range(-3,4) for v in range(-3,4))
        return mem[i,q]
    cell=lambda i,x:(int(x[0]//(L/2**i)),int(x[1]//(L/2**i)))
    heavy=lambda i,x:mQ(i,cell(i,x))>=a
    def ix(x):  # index of the smallest heavy cell containing x
        j=-1
        while j+1<I and heavy(j+1,x): j+=1
        return j
    # lengths: H (heavy cells), L (direct roads), F (feeders)
    Hlen=0;hv=set()
    for i in range(I):
        r=L/2**i; near=set((q[0]+u,q[1]+v) for q in counts[i] for u in range(-3,4) for v in range(-3,4))
        h=sum(1 for q in near if 0<=q[0]<2**i and 0<=q[1]<2**i and mQ(i,q)>=a)
        dens=k*(1/(math.sqrt(eps)*r)+2*math.sqrt(1+M*M*eps)/(math.sqrt(eps)*r)); Hlen+=h*49*r*r*dens
        if h==0: break
    IX=[ix(x) for x in P]; Flen=sum(2*k*math.sqrt(1+M*M*eps)*(L/2**j)/M for j in IX if j>=0)
    D=np.sqrt(((P[:,None]-P[None])**2).sum(-1)); iu=np.triu_indices(n,1); dd=D[iu]
    sc=np.maximum(0,np.ceil(np.log2(L/dd)-1e-12)).astype(int); sc=np.where(L/2.0**sc>=dd,sc+1,sc); sc=np.where((L/2.0**sc)*2<dd,sc-1,sc); sc=np.maximum(sc,0)
    J=np.array(IX); hx=(J[iu[0]]>=sc)&(J[iu[1]]>=sc); Dlen=dd[~hx].sum()
    worst=0;tested=0
    sel=rng.permutation(np.nonzero(hx)[0])[:pairs]
    for e in sel:
        x,y=P[iu[0][e]],P[iu[1][e]]; i=int(sc[e]); r=L/2**i; assert r<dd[e]*(1+1e-9) and dd[e]<=2*r*(1+1e-9)
        ang=math.atan2(*(y-x)[::-1]); j=round(ang*k/math.pi); th=j*math.pi/k; e1=np.array([math.cos(th),math.sin(th)]); e2=np.array([-e1[1],e1[0]])
        def climb(p,j0,sgn,target):   # from city p forward (sgn=1) or backward (-1) to a line of scale r; returns list of (u,v)
            u,v=p@e1,p@e2; path=[(u,v)]; rr=L/2**j0; sp=math.sqrt(eps)*rr; m=math.floor(v/sp)
            u+=sgn*rr/M; v=m*sp; path.append((u,v)); jj=j0
            while jj>i:
                rr=L/2**jj; sp=math.sqrt(eps)*rr; assert heavy(jj,p)
                if m%2:
                    g=rr/M; u1=(math.ceil(u/g-1e-9) if sgn>0 else math.floor(u/g+1e-9))*g; path.append((u1,v)); u=u1+sgn*g; m-=1; v=m*sp; path.append((u,v))
                q=u*e1+v*e2; c=(np.array(cell(jj,p))+.5)*rr; assert max(abs(q-c))<=3.5*rr
                m//=2; jj-=1
            return path,m
        pa,ma=climb(x,IX[iu[0][e]],1,i); pb,mb=climb(y,IX[iu[1][e]],-1,i); g=r/M; u,v=pa[-1]; sp=math.sqrt(eps)*r
        while ma!=mb:
            u1=math.ceil(u/g-1e-9)*g; pa.append((u1,v)); ma+=1 if mb>ma else -1; u=u1+g; v=ma*sp; pa.append((u,v))
        assert u<=pb[-1][0]+1e-9, "not monotone"
        path=pa+pb[::-1]; c=(np.array(cell(i,x))+.5)*r
        for (u,v) in path: q=u*e1+v*e2; assert max(abs(q-c))<=3.5*r
        ln=sum(math.dist(s,t) for s,t in zip(path,path[1:])); worst=max(worst,(ln/dd[e]-1)/eps); tested+=1
    return n,tested,worst,(Hlen+Flen+Dlen)/(n*eps**-.75),Dlen/(n*eps**-.75)
if __name__=="__main__":
    print("M=%d, proved bound on (stretch-1)/eps: %d"%(M,M*M//2))
    for kind in("uniform","clusters","two rows","lattice","one cluster"):
        for n,eps in((400,1/16),(900,1/64),(900,1/256),(1600,1/1024),(1600,1/8192)):
            r=run(kind,n,eps,1500); print(f"{kind:12s} n={r[0]:5d} eps=1/{round(1/eps):5d} routed pairs {r[1]:5d}  max (stretch-1)/eps {r[2]:7.2f}   length/(n eps^-3/4) {r[3]:9.1f}  direct roads {r[4]:.3f}",flush=True)
