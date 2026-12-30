"""Question 8.3, rigorous (interval second-order jets).  Flower: centre c, petals r1..r6,x,y in cyclic order, r_i=c=1, x=y=5-2sqrt6.
The gap of c,x,y is filled by 6 rounds of Soddy circles (1+3+...+243=364 disks).  n=373, 8 boundary disks, 7 disks of radius 1.
T = sum of all radii, Theta = angle sum at c.  Checks: Theta=2pi; multipliers of r_i and c positive; second derivative of T-mu*Theta in direction (1,-1) negative."""
from mpmath import iv
iv.dps=40
Z=iv.mpf(0)
class J:
    def __init__(s,v,x=Z,y=Z,xx=Z,xy=Z,yy=Z):s.t=[iv.mpf(k) if not hasattr(k,'a') else k for k in(v,x,y,xx,xy,yy)]
    def __add__(a,b):b=b if isinstance(b,J) else J(b);return J(*[p+q for p,q in zip(a.t,b.t)])
    __radd__=__add__
    def __mul__(a,b):
        b=b if isinstance(b,J) else J(b);A,B=a.t,b.t
        return J(A[0]*B[0],A[1]*B[0]+A[0]*B[1],A[2]*B[0]+A[0]*B[2],A[3]*B[0]+2*A[1]*B[1]+A[0]*B[3],A[4]*B[0]+A[1]*B[2]+A[2]*B[1]+A[0]*B[4],A[5]*B[0]+2*A[2]*B[2]+A[0]*B[5])
    __rmul__=__mul__
    def f(a,g,g1,g2):A=a.t;return J(g,g1*A[1],g1*A[2],g2*A[1]**2+g1*A[3],g2*A[1]*A[2]+g1*A[4],g2*A[2]**2+g1*A[5])
    def inv(a):v=a.t[0];return a.f(1/v,-1/v**2,2/v**3)
    def sqrt(a):q=iv.sqrt(a.t[0]);return a.f(q,1/(2*q),-1/(4*q**3))
def soddy(a,b,c):A,B,C=a.inv(),b.inv(),c.inv();return (A+B+C+2*((A*B+B*C+C*A).sqrt())).inv()
def angle(a,b,c):
    s=(b*c*((a+b)*(a+c)).inv()).sqrt();v=s.t[0];w=iv.sqrt(1-v*v);return 2*s.f(iv.atan2(v,w),1/w,v/w**3)
def fill(a,b,c,rounds):
    if rounds==0:return J(0),0,Z
    s=soddy(a,b,c);T,n,m=s,1,s.t[0]
    for t in((s,b,c),(a,s,c),(a,b,s)):u,k,mm=fill(*t,rounds-1);T=T+u;n+=k
    return T,n,m
x0=5-2*iv.sqrt(6);one=J(1);X=J(x0,1,0);Y=J(x0,0,1)
th=5*angle(one,one,one)+angle(one,one,X)+angle(one,X,Y)+angle(one,Y,one);print("Theta-2pi",th.t[0]-2*iv.pi)
G,n,m=fill(one,X,Y,6);T=7+0*X;T=X+Y+G+7;print("inserted disks",n,"largest inserted",m)
mu=T.t[1]/th.t[1];print("symmetric gradient:",T.t[1]-T.t[2],"mu",mu)
form=lambda A:A.t[3]+A.t[5]-2*A.t[4]
print("second derivative along (1,-1):",form(T)-mu*form(th))
R=J(1,1,0);d1=angle(one,R,one).t[1];d2=angle(one,R,J(x0)).t[1]
print("multiplier of r2..r5:",1-2*mu*d1,"\nmultiplier of r1,r6:",1-mu*(d1+d2))
C=J(1,1,0);dc=(5*angle(C,one,one)+2*angle(C,one,J(x0))+angle(C,J(x0),J(x0))).t[1];Gc=fill(C,J(x0),J(x0),6)[0].t[1];print("multiplier of c:",1+Gc-mu*dc)
