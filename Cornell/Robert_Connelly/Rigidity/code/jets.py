"""Second-order Taylor jets in (x,y) for radii of disks inserted in the gap of three mutually tangent disks (Descartes/Soddy)."""
import math
class J:
    __slots__=('v','x','y','xx','xy','yy')
    def __init__(s,v,x=0.,y=0.,xx=0.,xy=0.,yy=0.):s.v,s.x,s.y,s.xx,s.xy,s.yy=v,x,y,xx,xy,yy
    def __add__(a,b):
        b=b if isinstance(b,J) else J(b);return J(a.v+b.v,a.x+b.x,a.y+b.y,a.xx+b.xx,a.xy+b.xy,a.yy+b.yy)
    __radd__=__add__
    def __neg__(a):return J(-a.v,-a.x,-a.y,-a.xx,-a.xy,-a.yy)
    def __sub__(a,b):return a+(-b if isinstance(b,J) else -b)
    def __mul__(a,b):
        b=b if isinstance(b,J) else J(b)
        return J(a.v*b.v,a.x*b.v+a.v*b.x,a.y*b.v+a.v*b.y,a.xx*b.v+2*a.x*b.x+a.v*b.xx,a.xy*b.v+a.x*b.y+a.y*b.x+a.v*b.xy,a.yy*b.v+2*a.y*b.y+a.v*b.yy)
    __rmul__=__mul__
    def f(a,g,g1,g2):return J(g,g1*a.x,g1*a.y,g2*a.x*a.x+g1*a.xx,g2*a.x*a.y+g1*a.xy,g2*a.y*a.y+g1*a.yy)
    def inv(a):return a.f(1/a.v,-1/a.v**2,2/a.v**3)
    def sqrt(a):q=math.sqrt(a.v);return a.f(q,.5/q,-.25/q**3)
def soddy(a,b,c):
    A,B,C=a.inv(),b.inv(),c.inv();return (A+B+C+2*((A*B+B*C+C*A).sqrt())).inv()
def angle(a,b,c):  # angle at disk a in the triangle of tangent disks a,b,c : cos = 1-2bc/((a+b)(a+c))
    t=1-2*(b*c*((a+b)*(a+c)).inv()) if False else (b*c*((a+b)*(a+c)).inv())
    s=t.sqrt();v=s.v;return 2*s.f(math.asin(v),1/math.sqrt(1-v*v),v/(1-v*v)**1.5)
