"""Independent finite test of 11_triangular_limit.pdf. Evidence for the terms tested, not a proof for all n.
Run: python3 triangular_limit_check.py square N   or   masks   or   lift n m      (needs numpy, and for lift a C compiler)
square: rebuilds the tile of C_n from the circles, assigns the second differences by the stated rules, and tests exactly
  (i) they come from an integer function with Hessian A_n, (ii) the table of pairs, (iii) the burning rule.
masks: the table of possible masks at a vertex. lift: the function O on the triangular lattice, its Laplacian, and burning."""
import sys, cmath
import numpy as np
C={-3:(0,-1,0),-2:(1,1,2),-1:(1,1,0),0:(4,1,4)}
for n in range(1,13): C[n]=tuple(2*(C[n-1][i]+C[n-2][i]+C[n-3][i])-C[n-4][i] for i in range(3))
CORN=[(1,1),(1,-1),(-1,1),(-1,-1)]
def add(a,b): return a[0]+b[0],a[1]+b[1]
def neg(a): return -a[0],-a[1]
def vec(i,j):
    a,b,c=C[i];d,e,f=C[j]; X,Y=b*d-a*e,c*d-a*f
    w=cmath.sqrt(complex(X,Y)); x,y=round(w.real),round(w.imag)
    assert (x*x-y*y,2*x*y)==(X,Y); return x,y
F={-3:frozenset(),-2:frozenset({(0,0)}),-1:frozenset({(0,0)})}; ST={}
def build(n):
    par=[n-3,n-2,n-1]; good=[]
    for o in (par,par[::-1]):
        st=[]
        for j in range(3):
            i,k,l=o[j:]+o[:j]; v=vec(l,k); u=(v[0]+v[1],v[1]-v[0]); st+=[(i,u),(i,neg(u))]
        cells=set()
        for i,u in st: cells|={add(z,u) for z in F[i]}
        A=C[n]; keys={((A[0]+A[1])*x+A[2]*y,A[2]*x+(A[0]-A[1])*y) for x,y in cells}
        if len(cells)==A[0]: good.append((st,frozenset(cells)))
    return good
def pairs(n):   # returns cells, vertex second differences (g11,g22), mixed on cells
    if n<0: return {(0,0):0},{}
    mix={};pt={}
    cnt={}
    for i,u in ST[n]:
        if i==-3: continue
        mi,pi=PA[i]
        for z,v in mi.items():
            w=add(z,u); assert mix.get(w,v)==v,'mixed differences disagree on an overlap'; mix[w]=v
        for z,v in pi.items():
            w=add(z,u)
            if z in IN[i]: assert pt.get(w,v)==v; pt[w]=v
        for z in RIM[i]: cnt.setdefault(add(z,u),[]).append((i,u))
    for z in IN[n]:
        if z in pt: continue
        L=cnt[z]
        if len(L)==2: pt[z]=(0,1) if all(straight(i,(z[0]-u[0],z[1]-u[1])) for i,u in L) else (1,0)
        else: assert len(L)==3; pt[z]=(0,0)
    for z in RIM[n]: pt[z]=(0,1) if straight(n,z) else (1,0)
    return mix,pt
def straight(n,z):
    c=[t for t in CORN if add(z,t) in F[n]]; return len(c)==2 and c[0][1]==c[1][1]
IN={};RIM={};PA={}
def geometry(n):
    V={add(z,t) for z in F[n] for t in CORN}
    IN[n]={z for z in V if all(add(z,t) in F[n] for t in CORN)}; RIM[n]=V-IN[n]
def setup(N,quiet=False):
    import importlib.util,os
    here=os.path.dirname(os.path.abspath(__file__)); near=os.path.join(here,'bases.py')
    src=open(near if os.path.exists(near) else os.path.join(here,'..','spiral_20261226','bases.py')).read()
    import re,ast
    tab=ast.literal_eval(re.search(r'tables=(\{.*?\]\]\})',src,re.S).group(1))
    for n in (-3,-2,-1): geometry(n); PA[n]=({z:0 for z in F[n]},{})
    out={}
    for n in range(N+1):
        good=build(n); assert good,('no tiling order',n)
        for st,cells in good:
            ST[n]=st;F[n]=cells;geometry(n)
            if n<3:   # base cases: read the printed arrays
                R=tab[n]; g={(2*x+1-len(r),len(R)-1-2*y):a for y,r in enumerate(R) for x,a in enumerate(r) if a is not None}
                if set(g)!=IN[n]|RIM[n]: continue
                mix={(x,y):g[x+1,y+1]+g[x-1,y-1]-g[x+1,y-1]-g[x-1,y+1] for x,y in F[n]}
                pt={(x,y):(g[x+2,y]+g[x-2,y]-2*g[x,y],g[x,y+2]+g[x,y-2]-2*g[x,y]) for x,y in IN[n]}
                for z in RIM[n]: pt[z]=(0,1) if straight(n,z) else (1,0)
                PA[n]=(mix,pt)
            else: PA[n]=pairs(n)
            try: out[n]=verify(n)
            except AssertionError as e: err=e; continue
            break
        else: raise err
        if not quiet: print(n,C[n],out[n][0],flush=True)
    return out
def verify(n):
    c,p,q=C[n]; mix,pt=PA[n]
    # vertices of the integer grid are the doubled points (x,y) with fixed parity; torus key from A_n z in Z^2
    key=lambda z:(((c+0*p)*0+(1+p)*z[0]+q*z[1])%(4*c),(q*z[0]+(1-p)*z[1])%(4*c))
    U={};
    for z,v in pt.items(): k=key(z); assert U.get(k,v)==v,'pairs not periodic'; U[k]=v
    M={}
    for z,v in mix.items(): k=key((z[0]-1,z[1]-1)); assert k not in M; M[k]=v
    assert len(U)==len(M)==c and set(M.values())<={0,1}
    rep={key(z):z for z in pt}
    nb=lambda k,s:key(add(rep[k],s))
    for k in U:
        assert U[nb(k,(0,2))][0]-U[k][0]==M[k]-M[nb(k,(-2,0))]
        assert U[nb(k,(2,0))][1]-U[k][1]==M[k]-M[nb(k,(0,-2))]
    s=lambda f:sum(f)
    assert (2*s(v[0] for v in U.values()),2*s(v[1] for v in U.values()),2*s(M.values()))==(1+p,1-p,q)
    T={k:(1-v[0],-v[1]) for k,v in U.items()}
    assert set(T.values())<={(0,0),(1,-1),(1,0),(1,1),(2,1)}
    H=((2,0),(-2,0));A4=H+((0,2),(0,-2))
    def ok(ab,S):
        h=sum(t in S for t in H); a=len(S)
        return {(0,0):a==4,(1,-1):h==2,(1,0):h==2 or a>=3,(1,1):a>=2,(2,1):a>=1}[ab]
    # network avoided => the interior of the tile burns completely
    alive=set(IN[n]);todo=list(alive)
    while todo:
        z=todo.pop()
        if z in alive and not ok(T[key(z)],{t for t in A4 if add(z,t) in alive}):
            alive.discard(z); todo+=[add(z,t) for t in A4]
    assert not alive,'burning rule fails'
    # network: occupied sites force their neighbours along the network, and the network is connected with rank-two periods
    net={key(z) for z in RIM[n]}
    E={}
    for z in F[n]:
        for t in CORN:
            pass
    for z in RIM[n]:
        for t in A4:
            w=add(z,t); mid=((z[0]+w[0])//2,(z[1]+w[1])//2)
            side=[add(mid,(t[1]//2,t[0]//2)),add(mid,(-t[1]//2,-t[0]//2))]
            if sum(x in F[n] for x in side)==1: E.setdefault(key(z),set()).add(t)
    for k,S in E.items(): assert T[k]==(0,0) or (T[k]==(1,-1) and S<=set(H)),'network not forced'
    z0=next(iter(RIM[n]));pos={key(z0):z0};st=[z0];per=set()
    while st:
        z=st.pop()
        for t in E[key(z)]:
            w=add(z,t);k=key(w)
            if k in pos:
                d=(w[0]-pos[k][0],w[1]-pos[k][1])
                if d!=(0,0): per.add(d)
            else: pos[k]=w; st.append(w)
    assert set(pos)==net and any(a[0]*b[1]!=a[1]*b[0] for a in per for b in per),'network not connected'
    return 'ok: %d sites, %d on the network'%(c,len(net)),T,M,key,rep
def ceil2(x): return -((-x)//2)
def height(R,a,b):
    r=np.arange(-R-1,R+2);X,Y=np.meshgrid(r,r,indexing='ij')
    f=ceil2(X*Y+np.maximum(0,np.maximum(np.minimum(X,Y),np.minimum(-X-2*a,-Y-2*b))))
    g=f[1:-1,1:-1]
    return X[1:-1,1:-1],Y[1:-1,1:-1],2+f[2:,1:-1]+f[:-2,1:-1]+f[1:-1,2:]+f[1:-1,:-2]+f[2:,2:]+f[:-2,:-2]-6*g
def nabs(Z):
    P=np.pad(Z,1).astype(int); return P[2:,1:-1]+P[:-2,1:-1]+P[1:-1,2:]+P[1:-1,:-2]+P[2:,2:]+P[:-2,:-2]
def masks():
    want={(0,0):[15],(1,-1):[5,7,13,15],(1,0):[5,7,11,13,14,15],(1,1):[3,5,6,7,9,10,11,12,13,14,15],(2,1):list(range(1,16))}
    for (a,b),w in want.items():
        X,Y,h=height(16,a,b); assert h.max()<=5
        arm=[(X==0)&(Y>0),(Y==0)&(X>0),(X==-2*a)&(Y<-2*b),(Y==-2*b)&(X<-2*a)]
        for A in arm: assert (h[A]==5).all()
        good=[];zero=None
        for k in range(16):
            Z=np.zeros_like(X,bool)
            for i in range(4):
                if not k>>i&1: Z|=arm[i]
            for _ in range(60): Z|=(h+nabs(Z)>=6)
            if k and not any((Z&arm[i]).any() for i in range(4) if k>>i&1): good.append(k)
            if k==0: small=(abs(X)<=8)&(abs(Y)<=8); zero=(Z|~small|((X>0)&(Y>0))|((X<-2*a)&(Y<-2*b))).all()
        print((a,b),'possible masks',good,'as stated' if good==w else 'DIFFERENT','; mask zero',zero); assert good==w and zero
def lift(n,m):
    _,T,Mx,key,rep=setup(n,True)[n]; c,p,q=C[n]
    B=np.array([[2,m],[m,0]])-np.array([[1+p,q],[q,1-p]])/c
    # shortest period w=(0,k) of the square pattern
    base=next(iter(rep.values())); K=lambda i,j:key((base[0]+2*i,base[1]+2*j))
    k=next(k for k in range(1,4*c+1) if K(0,k)==K(0,0)); k2=next(k for k in range(1,4*c+1) if K(k,0)==K(0,0))
    W=np.rint(2*B@np.array([0,k])).astype(int); assert abs(2*B@np.array([0,k])-W).max()<1e-9
    lo=-4; n1=3*k2+12 if c<10 else 2*k2+12; n2=2*k+12
    a=np.zeros((n1,n2),int);b=a.copy();M=a.copy()
    for i in range(n1):
        for j in range(n2):
            kk=K(i+lo,j+lo); a[i,j],b[i,j]=T[kk]; M[i,j]=m-2*Mx[kk]
    D=np.zeros((n1+1,n2+1),int)
    s1=np.zeros((n1,n2+1),int)
    # integrate: D11=2a, D22=2b, mixed M
    first=np.zeros(n1,int)
    for i in range(1,n1): first[i]=first[i-1]+2*a[i,0]
    for j in range(n2): s1[:,j]=first+(M[:,:j].sum(1) if j else 0)
    s1[:,n2]=first+M.sum(1)
    col=np.zeros(n2+1,int)
    sl=np.zeros(n2+1,int)
    for j in range(1,n2): sl[j]=sl[j-1]+2*b[0,j]
    for j in range(1,n2+1): col[j]=col[j-1]+sl[j-1]
    D[0]=col
    for i in range(1,n1+1): D[i]=D[i-1]+s1[i-1]
    # parity normalisation D(p)=p1p2 mod 2 by an affine function
    I,J=np.meshgrid(np.arange(n1+1)+lo,np.arange(n2+1)+lo,indexing='ij')
    for e in range(8):
        if ((D+(e&1)*I+(e>>1&1)*J+(e>>2)-I*J)%2==0).all(): D=D+(e&1)*I+(e>>1&1)*J+(e>>2); break
    else: raise AssertionError('parity')
    ix=slice(1,n1-1),slice(1,n2-1)
    assert (D[2:n1,1:n2-1]+D[0:n1-2,1:n2-1]-2*D[1:n1-1,1:n2-1]==2*a[ix]).all() and (D[1:n1-1,2:n2]+D[1:n1-1,0:n2-2]-2*D[1:n1-1,1:n2-1]==2*b[ix]).all()
    cx=D[1:,:-1]-D[:-1,:-1]; cy=D[:-1,1:]-D[:-1,:-1]
    P0=np.stack([I[:-1,:-1],J[:-1,:-1]],-1)
    off=np.stack([cx,cy],-1)-P0@B.T; l=off.reshape(-1,2).mean(0); drift=abs(off-l).max()
    # region of z: x in [0,W1) and y0<=y<y0+height, shifted by l
    Hh=int((n1-10)*m); x=np.arange(-1,W[0]+1)+int(l[0]); y=np.arange(-m,Hh)+int(l[1])
    res=[];Binv=np.linalg.inv(B)
    for cut in ((60,30),(75,22)):
        O=np.empty((len(x),len(y)),int)
        for s in range(0,len(x),200):
            X,Y=np.meshgrid(x[s:s+200],y,indexing='ij'); t0=Binv[0,0]*(X-l[0])+Binv[0,1]*(Y-l[1]); t1=Binv[1,0]*(X-l[0])+Binv[1,1]*(Y-l[1])
            r0=np.rint(t0).astype(int);r1=np.rint(t1).astype(int);u0=(t0-r0)*m;u1=(t1-r1)*m
            L=lambda i,j:i*X+j*Y-D[i-lo,j-lo]
            f0=np.floor(t0).astype(int);f1=np.floor(t1).astype(int)
            ap,bp=a[r0-lo,r1-lo],b[r0-lo,r1-lo];XX=X-cx[r0-lo,r1-lo];YY=Y-cy[r0-lo,r1-lo]
            V=L(r0,r1)+np.maximum(0,np.maximum(np.minimum(XX,YY),np.minimum(-XX-2*ap,-YY-2*bp)))
            E1=np.maximum(L(f0,r1),L(f0+1,r1)); E2=np.maximum(L(r0,f1),L(r0,f1+1))
            Fa=np.minimum(L(f0+1,f1),L(f0,f1+1))
            v=(abs(u0)<=cut[0])&(abs(u1)<=cut[0])
            H=np.where(v,V,np.where(abs(u1)<=cut[1],E1,np.where(abs(u0)<=cut[1],E2,Fa)))
            O[s:s+200]=X*Y+ceil2(X*Y+H)
        res.append(O)
    assert (res[0]==res[1]).all(),'charts disagree'
    O=res[0]; h=O[2:,1:-1]+O[:-2,1:-1]+O[1:-1,2:]+O[1:-1,:-2]+O[2:,2:]+O[:-2,:-2]-6*O[1:-1,1:-1]
    print('C_%d, m=%d: drift %.1f, period along'%(n,m,drift),W,'sites',h.size,'Laplacian from',h.min(),'to',h.max()); assert h.max()<=5
    print('  half-plane below absent');burn(h,W,n1,m)
    print('  half-plane above absent');burn(h[::-1,::-1],W,n1,m)
def burn(h,W,n1,m):
    # quotient by W; start: everything below a line parallel to W is absent; everything above the box is kept present
    import ctypes,os,tempfile,subprocess
    src=r'''
    #include <stdlib.h>
    long run(const signed char*h,char*gone,long nx,long ny,long W2){ // cylinder: (x+nx,y+W2)~(x,y)
     static const int dx[6]={1,-1,0,0,1,-1},dy[6]={0,0,1,-1,1,-1};
     long cap=1<<20,top=0,cnt=0;long*st=malloc(cap*8);
     for(long i=0;i<nx*ny;i++){if(cap<top+8){cap*=2;st=realloc(st,cap*8);}st[top++]=i;
      while(top){long i0=st[--top];if(gone[i0])continue;long x=i0/ny,y=i0%ny;int g=0;long nb[6];
       for(int k=0;k<6;k++){long X=x+dx[k],Y=y+dy[k];if(X>=nx){X-=nx;Y-=W2;}if(X<0){X+=nx;Y+=W2;}
        if(Y<0){g++;nb[k]=-1;}else if(Y>=ny)nb[k]=-1;else{nb[k]=X*ny+Y;g+=gone[nb[k]];}}
       if(h[i0]+g>=6){gone[i0]=1;cnt++;for(int k=0;k<6;k++)if(nb[k]>=0&&!gone[nb[k]]){if(cap<top+8){cap*=2;st=realloc(st,cap*8);}st[top++]=nb[k];}}}}
     free(st);return cnt;}'''
    d=tempfile.mkdtemp(); S='/Library/Developer/CommandLineTools'
    open(d+'/b.c','w').write(src)
    cc=[S+'/usr/bin/clang','-isysroot',S+'/SDKs/MacOSX.sdk'] if os.path.exists(S) else ['cc','-fPIC']
    subprocess.check_call(cc+['-O2','-shared',d+'/b.c','-o',d+'/b.dylib'])
    lib=ctypes.CDLL(d+'/b.dylib'); lib.run.restype=ctypes.c_long
    nx,ny=h.shape; assert nx==W[0]
    hh=np.ascontiguousarray(h.astype(np.int8)); yy=np.arange(ny)[None,:]; xx=np.arange(nx)[:,None]
    gone=np.ascontiguousarray((yy<m/2+abs(W[1])+W[1]*xx/nx).astype(np.int8))
    lib.run(hh.ctypes.data_as(ctypes.c_void_p),gone.ctypes.data_as(ctypes.c_void_p),ctypes.c_long(nx),ctypes.c_long(ny),ctypes.c_long(int(W[1])))
    for q in (0.25,0.5,0.75,1): 
        yl=int(ny*q)-abs(int(W[1]))-4; print('   kept below %3d%% of the height: %d'%(100*q,(gone[:,:yl]==0).sum()))
if __name__=='__main__':
    a=sys.argv
    if a[1]=='square': setup(int(a[2]))
    elif a[1]=='masks': masks()
    else: lift(int(a[2]),int(a[3]))
