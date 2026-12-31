import numpy as np,itertools,math
from fractions import Fraction as Q
from numpy.polynomial import polynomial as poly

def direct(N,m,a,p,E):
 states=list(itertools.combinations(range(1,N+1),m)); b,cuts=E; h=len(cuts)-1
 rowmats=[]
 for j,pj in enumerate(p):
  T={}
  for X in states:
   xx=[X[-1]-N,*X]
   gi=[xx[i+1]-xx[i]-1 for i in range(m)]
   if j<h and tuple(x for x in X if x<=b)!=cuts[j]: continue
   for d in itertools.product(*(range(v+1) for v in gi)):
    Y=tuple(sorted(((X[i]-d[i]-1)%N)+1 for i in range(m)))
    if j<h:
     if tuple(y for y in Y if y<=b)!=cuts[j+1]: continue
     if any(any(z%N in (0,b) for z in range(X[i]-d[i],X[i])) for i in range(m)):continue
    assert (X,Y) not in T
    w=1.
    for i in range(m):
     x=X[i];y=x-d[i]
     w*=math.prod(1-a[(z-1)%N]*pj for z in range(xx[i]+1,y))
     if d[i]>0:w*=pj*math.sqrt(a[(x-1)%N]*a[(y-1)%N])
    T[X,Y]=(sum(d),w)
  rowmats.append(T)
 out={}
 for X in states:
  D={(X,0):1.}
  for T in rowmats:
   A={}
   for (x,k),v in D.items():
    for y in states:
     if (x,y) in T:
      dk,w=T[x,y]
      A[y,k+dk]=A.get((y,k+dk),0)+v*w
   D=A
  for (x,k),v in D.items():
   if x==X:
    assert k%N==0
    out[k//N]=out.get(k//N,0)+v
 return out

def contour(N,m,a,p,E,M=1200):
 b,cuts=E;h=len(cuts)-1;r=len(cuts[0]);x=cuts[0];y=cuts[-1];q=m-r
 P=[np.array([1.])]
 for ai in a: P+=[poly.polymul(P[-1],[1.,-ai])]
 def Pj(j,z):return poly.polyval(z,P[j])
 def g(z):return Pj(b,z)/z**(r+1)
 def J(z):return math.prod(1-pi/z for pi in p[:h])
 W=1.
 # pattern row product including empty tail for fixed closed block
 for j in range(h):
  xx=[0,*cuts[j]];yy=cuts[j+1]
  for i in range(r):
   W*=math.prod(1-a[z-1]*p[j] for z in range(xx[i]+1,yy[i]))
   if yy[i]<xx[i+1]: W*=p[j]*math.sqrt(a[yy[i]-1]*a[xx[i+1]-1])
  W*=math.prod(1-a[z-1]*p[j] for z in range((xx[-1] if r else 0)+1,b+1))
 exp=np.arange(min(-r-1,-r-h),max(-1,b-r-1)+1);n=len(exp)
 U=lambda z:np.array([z**(i-h-1) for i in range(1,h+1)])
 C=np.array([[int(k==i-h-1) for k in exp] for i in range(1,h+1)])
 def v(z):return z**exp
 def V(z):return v(z)/g(z)
 # inverse P_b coefficients for V0
 inv=np.zeros(h+3);inv[0]=1
 for i in range(1,len(inv)):inv[i]=-sum(P[b][j]*inv[i-j] for j in range(1,min(i,b)+1))
 def V0(z):
  vals=[]
  for k in exp+r+1:
   val=sum(inv[j]*z**(k+j) for j in range(max(0,-k)))
   if k==b:val+=1/P[b][-1]
   vals.append(val)
  return np.array(vals)
 def F(w,xi):
  co={}
  for j,c in enumerate(P[b]):
   k=j-r-1
   if k>0:
    for ell in range(k):co[ell]=co.get(ell,0)+c/g(w)*w**(k-ell-1)
   elif k<0:
    for ell in range(-1,k-1,-1):co[ell]=co.get(ell,0)-c/g(w)*w**(k-ell-1)
  # product d_i*J with Laurent integer powers
  for i in range(1,r+1):
   li=math.sqrt(a[x[i-1]-1])*w**(r+1-i)*Pj(x[i-1]-1,w)/Pj(b,w)
   coeff=np.array([1.])
   for aa in a[y[i-1]:b]:coeff=poly.polymul(coeff,[1.,-aa])
   for pi in p[:h]:coeff=poly.polymul(coeff,[-pi,1.])
   for j,c in enumerate(coeff):
    ell=i-r-1-h+j
    co[ell]=co.get(ell,0)+xi*li*math.sqrt(a[y[i-1]-1])*c
  assert all(abs(c)<1e-8 for k,c in co.items() if k not in exp)
  return np.array([co.get(k,0) for k in exp])
 D=lambda z:m/z-poly.polyval(z,poly.polyder(P[-1]))/Pj(N,z)
 out=np.zeros(N-m+1,complex)
 # noncritical radius .4 (varied ai)
 br=.4
 den=np.linalg.det(np.array([U(complex(pj)) for pj in p[:h]]).T)*math.prod(Pj(b,pj) for pj in p[:h])
 for j in range(M):
  B=br*np.exp(2j*np.pi*(j+.37)/M)
  co=-B*P[-1].astype(complex);co[m]+=1
  zz=np.roots(co[::-1])
  for ix in itertools.combinations(range(N),m):
   S=zz[list(ix)];R=zz[list(set(range(N))-set(ix))]
   B0=np.array([g(complex(pj))*(sum(V(w)/(D(w)*(pj-w)) for w in R)-V0(complex(pj))) for pj in p[:h]]).T
   value=0j
   # coefficient xi^r of degree <=r via finite differences
   for k in range(r+1):
    Mat=np.eye(n,dtype=complex)
    for w in S:Mat+=np.outer(v(w),F(w,k))/D(w)
    block=np.block([[np.zeros((h,h)),C],[B0,Mat]])
    value+=(-1)**(r-k)*math.comb(r,k)*np.linalg.det(block)/math.factorial(r)
   I=W*value/den
   A=math.prod(1-pj/z for z in R for pj in p)
   q0=(-1)**(m-1)*math.prod(a)*B*math.prod(R)
   out+=I*A*np.array([q0**k for k in range(N-m+1)])
 return out/M

cases=[(4,2,(2,((1,),(1,)))),(4,2,(2,((2,),(1,)))),(4,2,(2,((),()))),(5,3,(2,((1,2),(1,2)))),(5,2,(2,((2,),(2,),(1,)))),(6,3,(3,((2,3),(1,3),(1,2))))]
for N,m,E in cases:
 a=[.51+.17*i for i in range(N)];p=[.15+.05*i for i in range(N)]
 d=direct(N,m,a,p,E);c=contour(N,m,a,p,E,M=512)
 print(N,m,E,d,c,'max',max(abs(d.get(k,0)-x) for k,x in enumerate(c)),flush=True)
