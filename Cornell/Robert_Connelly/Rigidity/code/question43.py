"""Question 4.3 for the integer octagon P: (1) all planar realisations equivalent to P, (2) no average with any of them, under any isometry, is convex."""
import sympy as sp,numpy as np,itertools,math
P={1:(364,-130),2:(364,0),3:(351,104),4:(288,120)};Q={1:(286,-104),2:(364,0),3:(351,104),4:(312,156)}
for i in(1,2,3,4):P[i+4]=(-P[i][0],-P[i][1]);Q[i+4]=(-Q[i][0],Q[i][1])
d2=lambda X,i,j:(X[i][0]-X[j][0])**2+(X[i][1]-X[j][1])**2
c,s,x,y=sp.symbols('c s x y')
def fold(X,k,a,b):  # reflect node k in the line ab
    A,B,K=[sp.Matrix(X[t]) for t in(a,b,k)];d=B-A;v=K-A;r=A+2*(v.dot(d))/sp.Rational(d.dot(d))*d-v;return (r[0],r[1])
bodyA={'flat':{i:P[i] for i in(1,4,5,8)}};bodyA['folded']={**bodyA['flat'],5:fold(P,5,4,8)}
bodyB={'flat':{i:P[i] for i in(2,3,6,7)}};bodyB['folded']={**bodyB['flat'],7:fold(P,7,2,6)}
out=[]
for ka,A in bodyA.items():
    for kb,B in bodyB.items():
        for m in(1,-1):
            eq=[c*c+s*s-1]
            for i,j in((2,1),(3,4),(6,5),(7,8)):
                bx,by=B[i][0],m*B[i][1];X=c*bx-s*by+x;Y=s*bx+c*by+y;eq.append(sp.expand((X-A[j][0])**2+(Y-A[j][1])**2-d2(P,i,j)))
            G=sp.groebner(eq,x,y,s,c,order='grevlex');sols=[]
            if G.exprs==[1]:print(ka,kb,m,"no solutions even over C");continue
            G=G.fglm('lex');u=sp.Poly(G.exprs[-1],c)
            for r in sp.real_roots(u) if u.degree()>0 else []:
                sub=[g.subs(c,r) for g in G.exprs]
                for sv in sp.solve([sp.simplify(e) for e in sub if e!=0],[x,y,s],dict=True):
                    v={k:sp.nsimplify(w) for k,w in sv.items()}
                    if all(w.is_real for w in v.values()):sols.append((r,v[s],v[x],v[y]))
            print(ka,kb,"orientation",m,"degree in c:",u.degree(),"real solutions",sols)
            for r,sv,xv,yv in sols:
                R=dict(A)
                for i in(2,3,6,7):bx,by=B[i][0],m*B[i][1];R[i]=(sp.nsimplify(r*bx-sv*by+xv),sp.nsimplify(sv*bx+r*by+yv))
                dd=[d2(R,i,j)-d2(P,i,j) for i,j in itertools.combinations(range(1,9),2)];out.append((ka,kb,m,all(sp.simplify(t)==0 for t in dd),{i:(float(a),float(b)) for i,(a,b) in R.items()}))
print([(o[0],o[1],o[2],"congruent to P" if o[3] else "NOT congruent to P") for o in out])
for o in out:
    if o[3]:continue
    print("second realisation: agrees with Q:",all(abs(d2(o[4],i,j)-d2(Q,i,j))<1e-6 for i,j in itertools.combinations(range(1,9),2)))
p=np.array([P[i] for i in range(1,9)],float)/100;e=np.roll(p,-1,0)-p
for mir in(1,-1):
    q=np.array([Q[i] for i in range(1,9)],float)/100*[1,mir];f=np.roll(q,-1,0)-q;t=np.linspace(0,2*np.pi,200001)[:,None]
    fx=np.cos(t)*f[:,0]-np.sin(t)*f[:,1];fy=np.sin(t)*f[:,0]+np.cos(t)*f[:,1];ax=(e[:,0]+fx)/2;ay=(e[:,1]+fy)/2
    T=ax*np.roll(ay,-1,1)-ay*np.roll(ax,-1,1);L=max(np.linalg.norm(e,axis=1)*np.linalg.norm(np.roll(f,-1,0),axis=1)+np.linalg.norm(f,axis=1)*np.linalg.norm(np.roll(e,-1,0),axis=1))/4
    print("mirror",mir,"min over rotations of (largest turn)",T.max(1).min(),"max over rotations of (smallest turn)",T.min(1).max(),"grid error bound",L*np.pi/200000)
