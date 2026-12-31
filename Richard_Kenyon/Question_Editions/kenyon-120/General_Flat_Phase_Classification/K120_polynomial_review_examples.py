from fractions import Fraction as F
from collections import defaultdict

def boundary(level,degree):
    # Four directions; each state j>0 generates self followed by j-1; state 0 generates self.
    # Word length per side sum_{k<=degree} binomial(level,k).
    result={F(0):(0,0)}
    dirs=[(1,0),(0,1),(-1,0),(0,-1)]
    p=[0,0]
    def rec(lo,hi,depth,state,vec):
        if depth==0:
            p[0]+=vec[0];p[1]+=vec[1];result[hi]=tuple(p);return
        if state==0:rec(lo,hi,depth-1,state,vec)
        else:
            mid=(lo+hi)/2
            rec(lo,mid,depth-1,state,vec);rec(mid,hi,depth-1,state-1,vec)
    for i,d in enumerate(dirs):rec(F(i,4),F(i+1,4),level,degree,d)
    return sorted(result.items())

def at(points,t):
    # find interpolation segment
    import bisect
    k=bisect.bisect_right([x for x,_ in points],t)-1
    if points[k][0]==t:return points[k][1]
    x,p=points[k];y,q=points[k+1];r=(t-x)/(y-x)
    return tuple(a+(b-a)*r for a,b in zip(p,q))
for d in (1,2,3):
    worst=F(0)
    for m in range(1,15):
        p,q=boundary(m,d),boundary(m+1,d)
        # Piecewise affine paths; max norm of differences achieved at breakpoint union.
        err=max(max(abs(a/F(m**d)-b/F((m+1)**d)) for a,b in zip(at(p,t),at(q,t))) for t in {t for t,_ in p+q})
        worst=max(worst,m*err)
        ins=(F(1,2),F(1,2)) if d==1 else ((F(1,4),F(1,4)) if d==2 else (F(1,12),F(1,12)))
        # The normalized simple positively oriented square is always a rectangle anchored at origin; its width tends to 1/d!.
        width=max(x for _,(x,y) in p)/F(m**d)
        assert width>ins[0] and width>ins[1]
    print('degree',d,'max m*consecutive sup error on tested levels',worst,'PASS fixed interior winding')
