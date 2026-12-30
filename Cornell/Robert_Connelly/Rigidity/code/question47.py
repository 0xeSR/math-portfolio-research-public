"""Question 4.7 of arXiv 2409.09465: a flexible strictly convex braced octagon whose graph is generically rigid (Laman).
K_{3,3} inside Dixon's second mechanism (rectangles (+-a,+-b), (+-c,+-d)) plus two nodes of degree 2 over the two missing sides."""
import sympy as sp,itertools,random
E=[(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,1),(1,4),(2,5),(2,7),(4,7),(5,8)]
a,b,c,d,x,y=sp.symbols('a b c d x y')
P={1:(a,b),2:(c,d),3:(0,x),4:(-c,d),5:(-a,b),6:(-y,0),7:(-a,-b),8:(-c,-d)}
sgn=lambda e:sp.expand((P[e[0]][0]-P[e[1]][0])**2+(P[e[0]][1]-P[e[1]][1])**2)
S,p,q=sp.symbols('S p q')
for e in E:
    f=sgn(e)
    if 3 in e or 6 in e:print(e,sp.factor(f) if False else f);continue
    r=sp.expand(f-(a*a+b*b+c*c+d*d)).subs({a*c:p,b*d:q});print(e,"= S +",r);assert r.free_symbols<={p,q}
# motion through (3,1,1,3)
def conf(t):
    t=sp.Rational(t);T=20-t**2-9/t**2;D=sp.sqrt((T+sp.sqrt(T**2-36))/2);A=3/t;B=3/D
    v={a:A,b:B,c:t,d:D,x:D+sp.sqrt(sp.Rational(5,4)-t**2),y:A+sp.sqrt(sp.Rational(5,4)-B**2)};return {i:(sp.N(sp.sympify(P[i][0]).subs(v),50),sp.N(sp.sympify(P[i][1]).subs(v),50)) for i in P}
d2=lambda X,i,j:(X[i][0]-X[j][0])**2+(X[i][1]-X[j][1])**2
C0=conf(1);print({k:(float(u),float(w)) for k,(u,w) in C0.items()})
for t in('0.93','0.97','1','1.03','1.07','1.1'):
    C=conf(t);err=max(abs(d2(C,*e)-d2(C0,*e)) for e in E);cr=min((C[j][0]-C[i][0])*(C[k][1]-C[i][1])-(C[j][1]-C[i][1])*(C[k][0]-C[i][0]) for i,j,k in itertools.combinations(range(1,9),3))
    print("c =",t,"largest change of a bar %.1e"%err,"strictly convex:",bool(cr>0),"distance 2-4: %.4f"%float(sp.sqrt(d2(C,2,4))))
# generic rank
M=2**31-1;X={v:(random.randrange(M),random.randrange(M)) for v in P}
R=sp.zeros(len(E),16)
def rk(ed):
    A=[]
    for i,j in ed:
        r=[0]*16
        for k in(0,1):z=(X[i][k]-X[j][k])%M;r[2*i-2+k]=z;r[2*j-2+k]=-z%M
        A.append(r)
    k=0
    for col in range(16):
        h=next((h for h in range(k,len(A)) if A[h][col]),None)
        if h is None:continue
        A[k],A[h]=A[h],A[k];iv=pow(A[k][col],-1,M);A[k]=[z*iv%M for z in A[k]]
        for g in range(k+1,len(A)):w=A[g][col];A[g]=[(s-w*t)%M for s,t in zip(A[g],A[k])]
        k+=1
    return k
print("bars",len(E),"generic rank",rk(E),"= 2n-3 =",13)
