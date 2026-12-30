"""p: p2=a2(1,0), p4=a4(c,s), p1=a1(c,s)+B(-s,c), p3=(a3,G), p_{i+4}=-p_i.  q: q2=(a2,0), q4=(a4,h), q1=(a1,h+eB), q3=(a3,dG), q_{i+4}=mirror (-,+).
Bars 14,45,48,26,23,27 hold identically; 12 and 34 give a1 and a3 (linear)."""
from fractions import Fraction as F
import itertools,math,sys
E=[(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,1),(1,4),(5,8),(4,8),(2,6),(2,7),(3,6)]
def make(a2,a4,B,G,h,c,s,e,d):
    # 12: a2(a1 c - B s) = a1 a2 + (B^2-(eB+h)^2)/2 ; 34: a4(a3 c + G s) = a3 a4 + (G^2-(dG-h)^2)/2
    a1=(a2*B*s+(B*B-(e*B+h)**2)/2)/(a2*(c-1));a3=(-a4*G*s+(G*G-(d*G-h)**2)/2)/(a4*(c-1))
    p={1:(a1*c-B*s,a1*s+B*c),2:(a2,F(0)),3:(a3,G),4:(a4*c,a4*s)};q={1:(a1,h+e*B),2:(a2,F(0)),3:(a3,d*G),4:(a4,h)}
    for i in(1,2,3,4):p[i+4]=(-p[i][0],-p[i][1]);q[i+4]=(-q[i][0],q[i][1])
    return p,q
def cr(p,i,j,k):return (p[j][0]-p[i][0])*(p[k][1]-p[i][1])-(p[j][1]-p[i][1])*(p[k][0]-p[i][0])
def convex(p):
    s=cr(p,1,2,3)
    if s==0:return False
    return all(cr(p,i,j,k)*s>0 for i,j,k in itertools.combinations(range(1,9),3))
def d2(p,i,j):return (p[i][0]-p[j][0])**2+(p[i][1]-p[j][1])**2
if __name__=="__main__":
    part,parts=int(sys.argv[1]),int(sys.argv[2]);best=[]
    trig=[]
    for m in range(1,7):
        for n in range(1,7):
            if math.gcd(m,n)==1:
                t=F(m,n);trig.append(((1-t*t)/(1+t*t),2*t/(1+t*t)))
    trig=[(c,s*g) for c,s in trig for g in(1,-1)];cnt=0
    rg=range(-6,7)
    for idx,(a2,a4) in enumerate(itertools.product(range(1,9),repeat=2)):
        if idx%parts!=part or math.gcd(a2,a4)>4:continue
        for sg in(1,-1):
            for c,s in trig:
                for B in range(1,7):
                    for b in(B,-B):
                        for G0 in range(1,7):
                            for G in(G0,-G0):
                                for h in range(1,7):
                                    for e in(1,-1):
                                        # quick reject with floats
                                        for d in(1,-1):
                                            p,q=make(F(a2),F(a4*sg),F(b),F(G),F(h),c,s,e,d) if False else (None,None)
                                            fa1=(a2*b*float(s)+(b*b-(e*b+h)**2)/2)/(a2*(float(c)-1));A4=a4*sg
                                            fa3=(-A4*G*float(s)+(G*G-(d*G-h)**2)/2)/(A4*(float(c)-1))
                                            P=[(fa1*float(c)-b*float(s),fa1*float(s)+b*float(c)),(a2,0.),(fa3,G),(A4*float(c),A4*float(s))];P+=[(-x,-y) for x,y in P]
                                            sg0=0;ok=True
                                            for i in range(8):
                                                u,v,w=P[i],P[(i+1)%8],P[(i+2)%8];z=(v[0]-u[0])*(w[1]-v[1])-(v[1]-u[1])*(w[0]-v[0])
                                                if abs(z)<1e-6 or z*sg0<0:ok=False;break
                                                sg0=z
                                            if not ok:continue
                                            p,q=make(F(a2),F(A4),F(b),F(G),F(h),c,s,e,d)
                                            if not convex(p):continue
                                            assert all(d2(p,*x)==d2(q,*x) for x in E)
                                            if all(d2(p,i,j)==d2(q,i,j) for i,j in itertools.combinations(range(1,9),2)):continue
                                            D=math.lcm(*[t.denominator for v in list(p.values())+list(q.values()) for t in v]);M=max(abs(t*D) for v in list(p.values())+list(q.values()) for t in v)
                                            cnt+=1;best.append((int(M),D,(a2,A4,b,G,h,str(c),str(s),e,d)))
        best=sorted(best)[:5]
    print(part,"count",cnt)
    for b in best:print("  ",b)
