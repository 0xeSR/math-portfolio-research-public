"""Question 8.2, rigorous. 7 disks: interior c (radius 1), e; boundary x,q,y,p2,p1 in this cyclic order; edges c-e, c-x,c-q,c-y, e-x,e-y,e-p1,e-p2.
V= : c,q,p1,p2.  V- : e.  V0 : x,y.   Start: r_x=r_y=2, r_e=E, q and p determined by the angle sums at c and e.
For x=2+s+d, y=2+s-d the angle sums determine s(d), r_e(d)=E+a d^2+b d^4+...  Interval Taylor series in d up to order 4, for E in small intervals.
Claim: a<0 at one end, a>0 at the other end, b>0 on the whole interval => some E* has a=0<b."""
from mpmath import iv,mp,mpf
iv.dps=50;N=5
def I(x):return x if hasattr(x,'a') else iv.mpf(x)
class S:
    def __init__(s,c):s.c=[I(x) for x in c]+[iv.mpf(0)]*(N-len(c))
    def __add__(a,b):b=b if isinstance(b,S) else S([b]);return S([x+y for x,y in zip(a.c,b.c)])
    __radd__=__add__
    def __mul__(a,b):
        b=b if isinstance(b,S) else S([b]);return S([sum((a.c[i]*b.c[k-i] for i in range(k+1)),iv.mpf(0)) for k in range(N)])
    __rmul__=__mul__
    def inv(a):
        o=[1/a.c[0]]
        for k in range(1,N):o.append(-sum((a.c[i]*o[k-i] for i in range(1,k+1)),iv.mpf(0))/a.c[0])
        return S(o)
    def sqrt(a):
        o=[iv.sqrt(a.c[0])]
        for k in range(1,N):o.append((a.c[k]-sum((o[i]*o[k-i] for i in range(1,k)),iv.mpf(0)))/(2*o[0]))
        return S(o)
    def asin(a):  # derivative a'/sqrt(1-a^2)
        r=((-1*(a*a))+1).sqrt().inv();da=[(k+1)*a.c[k+1] for k in range(N-1)]
        d=[sum((da[i]*r.c[k-i] for i in range(k+1)),iv.mpf(0)) for k in range(N-1)]
        t=a.c[0];return S([iv.atan2(t,iv.sqrt(1-t*t))]+[d[k]/(k+1) for k in range(N-1)])
def th(a,b,c):
    a,b,c=[t if isinstance(t,S) else S([t]) for t in(a,b,c)];return 2*((b*c*((a+b)*(a+c)).inv()).sqrt().asin())
def root(f,lo,hi,n=170):  # f increasing point function in mp; returns a rigorous enclosure by interval sign checks
    lo,hi=mpf(lo),mpf(hi)
    for _ in range(n):
        m=(lo+hi)/2;v=f(iv.mpf(m))
        if v.b<0:lo=m
        elif v.a>0:hi=m
        else:break
    return lo,hi
two=iv.mpf(2);TP=2*iv.pi
def enclosures(E):  # E interval [E1,E2]; q decreases/increases monotonically: enclose via both ends
    def q_of(e):return root(lambda q:(2*th(1,q,two)+2*th(1,two,e)).c[0]-TP,'1e-3','1e6')
    def p_of(e):return root(lambda p:(2*th(e,p,two)+th(e,p,p)+2*th(e,two,1)).c[0]-TP,'1e-3','1e6')
    a,b=iv.mpf(E.a),iv.mpf(E.b);Q=q_of(a)+q_of(b);P=p_of(a)+p_of(b)
    return iv.mpf([min(Q),max(Q)]),iv.mpf([min(P),max(P)])
def coeffs(E):
    q,p=enclosures(E)
    def sums(s2,s4,e2,e4):
        x=S([two,1,s2,0,s4]);y=S([two,-1,s2,0,s4]);e=S([E,0,e2,0,e4])
        return th(1,q,x)+th(1,q,y)+th(1,x,e)+th(1,y,e), th(e,p,x)+th(e,p,y)+th(e,x,1)+th(e,y,1)+th(e,p,p)
    # order 2 and 4 are linear in the newest unknowns, with the same matrix M
    z=iv.mpf(0);A0=sums(z,z,z,z)
    Ms=[sums(iv.mpf(1),z,z,z),sums(z,z,iv.mpf(1),z)]
    M=[[Ms[j][i].c[2]-A0[i].c[2] for j in(0,1)] for i in(0,1)];D=M[0][0]*M[1][1]-M[0][1]*M[1][0]
    def solve(r):return ((-r[0]*M[1][1]+r[1]*M[0][1])/D,(-M[0][0]*r[1]+M[1][0]*r[0])/D)
    s2,e2=solve([A0[0].c[2],A0[1].c[2]]);A1=sums(s2,z,e2,z);s4,e4=solve([A1[0].c[4],A1[1].c[4]])
    return e2,e4,D,q,p
if __name__=="__main__":
    lo,hi=mpf('1.2'),mpf('1.35')
    f=lambda m:coeffs(iv.mpf(m))[0]
    print("a(1.2)",f(lo),"\na(1.35)",f(hi))
    for _ in range(60):
        m=(lo+hi)/2;v=f(m)
        if v.b<0:lo=m
        elif v.a>0:hi=m
        else:break
    # widen to a clean certificate interval
    L,H=lo-mpf(10)**-12,hi+mpf(10)**-12
    aL,aH=coeffs(iv.mpf(L))[0],coeffs(iv.mpf(H))[0];e2,e4,D,q,p=coeffs(iv.mpf([L,H]))
    mp.dps=20;print("E* in",mp.mpf(L),mp.mpf(H));print("a at the ends:",aL,aH);print("b on the interval:",e4);print("det:",D);print("q:",q,"\np:",p)
    print("CERTIFIED" if aL.b*aH.a<0 and (aL.b<0<aH.a or aH.b<0<aL.a) and (e4.a>0 or e4.b<0) and (D.a>0 or D.b<0) else "NOT CERTIFIED", "sign of b:", "+" if e4.a>0 else "-")
