"""Random test of the geometric steps in the lower bound (Section 2): R = eps^(-1/4)."""
import numpy as np, math
rng=np.random.default_rng(5); bad=dict(width=0,length=0,inS=0,SinT=0,half=0); N=0; mx=dict(width=0,trans=0,dist=0,line=0)
for _ in range(200000):
    eps=10**rng.uniform(-8,-2); R=eps**-.25; q=math.sqrt(eps); D=rng.uniform(R,2*R)
    # a point z on the extreme ellipse |z-x|+|z-y| <= (1+eps)D, x=0, y=(D,0)
    A=(1+eps)*D/2; B=D/2*math.sqrt((1+eps)**2-1); t=rng.uniform(0,2*math.pi); s=1 if rng.random()<.6 else math.sqrt(rng.random())
    z=np.array([D/2+s*A*math.cos(t),s*B*math.sin(t)]); N+=1
    bad['width']+=abs(z[1])>2*R*q*(1+1e-12); bad['length']+=np.hypot(*z)>3*R; mx['width']=max(mx['width'],abs(z[1])/(R*q))
    al=rng.choice([-1,1])*math.pi*q*(1 if rng.random()<.6 else rng.random()); u=np.array([math.cos(al),math.sin(al)]); w=np.array([-u[1],u[0]])
    for p in(np.zeros(2),np.array([D,0.])):
        d=p-z; bad['inS']+=abs(d@u)>3*R*(1+1e-12) or abs(d@w)>12*R*q; mx['trans']=max(mx['trans'],abs(d@w)/(R*q))
    c=z+u*3*R*rng.choice([-1,1])+w*12*R*q*rng.choice([-1,1])      # corners of S (T is convex, so corners suffice)
    bad['SinT']+=np.hypot(*c)>9*R or abs(c[1])>43*R*q; mx['dist']=max(mx['dist'],np.hypot(*c)/R); mx['line']=max(mx['line'],abs(c[1])/(R*q))
    # route = random polygonal path inside the allowed length: at least half of it nearly straight
    k=rng.integers(2,40); x=np.sort(rng.uniform(0,D,k-1)); y=rng.normal(size=k-1)*D*q*10**rng.uniform(-2,.3); P=np.r_[[[0,0]],np.c_[x,y],[[D,0]]]
    e=np.diff(P,axis=0); L=np.hypot(e[:,0],e[:,1])
    if L.sum()<=(1+eps)*D:
        ang=np.arctan2(np.abs(e[:,1]),np.abs(e[:,0])); bad['half']+=L[ang<=math.pi*q].sum()<D/2*(1-1e-12)
print("samples",N,"violations",bad); print("largest values (allowed): width %.2f (2), transverse %.2f (12), distance/R %.2f (9), line %.2f (43)"%(mx['width'],mx['trans'],mx['dist'],mx['line']))
print("area of T:",18*86,"K:",2+2*18*86,"  pair constant 3pi/16 = %.3f >= 1/2"%(3*math.pi/16))
