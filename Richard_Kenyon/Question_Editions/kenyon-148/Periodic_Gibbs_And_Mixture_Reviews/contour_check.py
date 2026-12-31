import numpy as np,itertools,math
from fractions import Fraction as F

def direct(N,m,pj):
 states=list(itertools.combinations(range(N),m))
 rowmats=[]
 for p in pj:
  T={}
  for x in states:
   g=[x[i]- (x[i-1] if i else x[-1]-N)-1 for i in range(m)]
   for d in itertools.product(*(range(v+1) for v in g)):
    y=tuple(sorted((x[i]-d[i])%N for i in range(m)))
    assert (x,y) not in T
    T[x,y]=(sum(d),math.prod((1-p)**(g[i]-d[i])*p**(d[i]>0) for i in range(m)))
  rowmats.append(T)
 out={}
 for x in states:
  D={(x,0):F(1)}
  for T in rowmats:
   E={}
   for (a,k),v in D.items():
    for b in states:
     if (a,b) in T:
      dk,w=T[a,b]
      E[b,k+dk]=E.get((b,k+dk),0)+v*w
   D=E
  for (a,k),v in D.items():
   if a==x:
    assert k%N==0
    out[k//N]=out.get(k//N,0)+v
 return out

def contour(N,m,pj,M=1024):
 s=m/N;b=.19
 r=np.exp(N*(s*np.log(s)+(1-s)*np.log(1-s)+b))
 out=np.zeros(N-m+1,complex)
 for j in range(M):
  B=r*np.exp(2j*np.pi*(j+.37)/M)
  co=np.array([-B*(-1)**i*math.comb(N,i) for i in range(N+1)])
  co[m]+=1
  zz=np.roots(co[::-1])
  for R in itertools.combinations(zz,N-m):
   Hr=1+sum((1-z)/(m+(N-m)*z) for z in R)
   A=math.prod((1-float(p)/z) for z in R for p in pj)
   q=(-1)**(m-1)*B*math.prod(R)
   out += Hr*A*np.array([q**k for k in range(N-m+1)])
 return out/M

n=0;mx=0
for N in range(2,8):
 for m in range(1,N):
  pj=[F((j%3)+1,5) for j in range(N)]
  d=direct(N,m,pj)
  c=contour(N,m,pj)
  err=max(abs(float(d.get(k,0))-z) for k,z in enumerate(c))
  mx=max(mx,err);n+=len(c)
  assert err<1e-6,(N,m,c,d,err)
print(n,'coefficients match; max error',mx)
