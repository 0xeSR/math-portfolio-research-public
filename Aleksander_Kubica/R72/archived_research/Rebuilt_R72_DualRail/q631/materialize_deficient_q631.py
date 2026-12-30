import numpy as np, collections
from sympy import Matrix, I as symI, Rational, conjugate, zeros, eye
from sympy.polys.matrices import DomainMatrix
from sympy import QQ_I
p=1009
ii=next(j for j in range(p) if j*j%p==p-1)
I=np.eye(2,dtype=complex);H=np.array([[1,1],[1,-1]],complex);S=np.diag([1,1j]);X=np.array([[0,1],[1,0]],complex);Y=np.array([[0,-1j],[1j,0]],complex);Z=np.diag([1,-1]);CX=np.eye(4,dtype=complex)[[0,1,3,2]];SW=np.eye(4,dtype=complex)[[0,2,1,3]]
P=[np.kron(a,b) for a in [I,X,Y,Z] for b in [I,X,Y,Z]]
gens=[np.kron(H,I),np.kron(I,H),np.kron(S,I),np.kron(I,S),CX];names=['H1','H2','S1','S2','CX']
def norm(U):
 x=U.flatten();z=x[np.flatnonzero(x)[0]]
 # All stored entries Gaussian integers with small exactly represented coordinates.
 assert np.array_equal(x.real,x.real.astype(np.int64)) and np.array_equal(x.imag,x.imag.astype(np.int64))
 num=x*z.conjugate();den=int(z.real)**2+int(z.imag)**2
 ar=num.real.astype(np.int64);ai=num.imag.astype(np.int64)
 assert np.array_equal(num.real,ar) and np.array_equal(num.imag,ai)
 assert not np.any(ar%den) and not np.any(ai%den)
 ar=ar//den; ai=ai//den
 assert np.all((ar*ar+ai*ai==0)|(ar*ar+ai*ai==1))
 return (ar+1j*ai).reshape(4,4)
def key(U):return tuple(norm(U).flatten())
d={key(np.eye(4)):(np.eye(4),[]) };queue=collections.deque(d.values())
while queue:
 u,w=queue.popleft()
 for g,n in zip(gens,names):
  v=norm(g@u);k=key(v)
  if k not in d:d[k]=(v,w+[n]);queue.append((v,w+[n]))
print('GROUP',len(d),flush=True)
cov=[np.linalg.matrix_power(np.kron(S,I),a)@np.linalg.matrix_power(np.kron(I,S),b)@np.linalg.matrix_power(SW,c) for a in range(4) for b in range(4) for c in range(2)]
def mod(A):
 ar=A.real.astype(np.int64); ai=A.imag.astype(np.int64)
 assert np.array_equal(A.real,ar) and np.array_equal(A.imag,ai)
 return (ar+ii*ai)%p
def pivots(A):
 A=A.copy()%p;n,m=A.shape;out=[];i=0
 for j in range(m):
  if i>=n:break
  nz=np.flatnonzero(A[i:,j])
  if not len(nz):continue
  k=i+nz[0];A[[k,i]]=A[[i,k]];A[i]=A[i]*pow(int(A[i,j]),-1,p)%p
  A[i+1:]=(A[i+1:]-A[i+1:,j:j+1]*A[i:i+1])%p;out.append(j);i+=1
 return out
def exactM(A):
 assert np.array_equal(A.real,A.real.astype(np.int64)) and np.array_equal(A.imag,A.imag.astype(np.int64))
 return Matrix([[int(a.real)+int(a.imag)*symI for a in row] for row in A])
def exactrank(A):return DomainMatrix.from_Matrix(exactM(A)).convert_to(QQ_I).rank()
V0=np.array([[int((j&k)==0 and (j|k)==x) for x in range(4)] for j in range(4) for k in range(4)],complex)
L=np.array([[0,1],[0,0]],complex);mat=[np.kron(a,b) for a in [I,L] for b in [I,L]]
weights=np.array([4,2,2,1],int)
def margmat(W, weights=weights):
 n,s=W.shape;assert n==64
 # v_i column shape 4,4,4; trace B2 with weight and trace B1
 A=[]
 for i in range(s):
  for j in range(s):
   a=W[:,i].reshape(4,4,4);b=W[:,j].reshape(4,4,4).conj()
   M=np.einsum('abd,ced,d->abce',a,b,weights)+np.einsum('adb,cde,d->abce',a,b,weights)
   A.append(M.flatten())
 return np.stack(A,axis=1)
def DM(M):return DomainMatrix.from_Matrix(M).convert_to(QQ_I)
def inv(M):return DM(M).inv().to_Matrix()
def mult(A,B):return DM(A).matmul(DM(B)).to_Matrix()
def add(A,B):return DM(A).add(DM(B)).to_Matrix()
def pd_check(A):
 assert A==A.conjugate().T
 # exact LDL on Hermitian matrix, use rational arithmetic
 D=DM(A).to_list()
 n=len(D);pivs=[]
 for j in range(n):
  a=D[j][j]
  if a.y!=0 or a.x<=0:return False, j
  pivs.append(a.x)
  c=[D[i][j]/a for i in range(j+1,n)]
  for ii,i in enumerate(range(j+1,n)):
   for k in range(j+1,n):
    D[i][k]-=c[ii]*D[j][k]
 return True, min(pivs)
def Rq(u,kraus,q):
 k=int(np.sum(np.abs(u[:,0])**2));a=np.array([0,1,1,2]);g=1-q
 coef=np.array([g**a0*(g/q)**a1/(4*k) for a0 in a for a1 in a])
 return (kraus*coef[None,:])@kraus.conj().T
def mapq(W,q):
 a=W.reshape(4,4,4,-1);weights=np.array([1,q,q,q*q])
 A=np.einsum('abdi,cedj,d->abceij',a,a.conj(),weights)+np.einsum('adbi,cdej,d->abceij',a,a.conj(),weights)
 return A.reshape(256,-1)/2


def sym(Y):
 a=Y.reshape([4]*6);return (a+a.transpose(0,2,1,3,5,4)).reshape(64,64)/2
def Mfull(Y,q):
 return np.einsum('abdced,d->abce',Y.reshape([4]*6),np.array([1,q,q,q*q])).reshape(16,16)
def right(Z,q):
 W=np.diag([1,q,q,q*q]);tau=W/np.trace(W@W);ZA=np.einsum('abcd,bd->ac',Z.reshape([4]*4),W)
 A=np.kron(Z,tau).reshape([4]*6)
 return A.reshape(64,64)+A.transpose(0,2,1,3,5,4).reshape(64,64)-np.kron(np.kron(ZA,tau),tau)
def projAffine(Y,R,q):
 Y=sym((Y+Y.conj().T)/2);return Y+right(R-Mfull(Y,q),q)
def projPSD(Y,eps):
 ev,V=np.linalg.eigh((Y+Y.conj().T)/2);return (V*np.maximum(ev,eps)[None,:])@V.conj().T

from sympy import re,im,lcm
from sympy import kronecker_product as kp
from math import lcm as mlcm
def exact_rounded(A, den=10**12):
 assert np.max(np.abs(A))<1000000
 ints=np.rint(A.real*den).astype(np.int64)+1j*np.rint(A.imag*den).astype(np.int64)
 # float complex stores exact ints only if <2^53
 assert np.max(np.abs(ints.real))<2**53 and np.max(np.abs(ints.imag))<2**53
 return exactM(ints)/den
def npq(A):
 return np.array(A.tolist(),dtype=complex)
last_B=None
def diagcert(A):
 global last_B
 assert A==A.conjugate().T
 L=np.linalg.cholesky(npq(A))
 B=exact_rounded(np.linalg.inv(L),10**8)
 last_B=B
 den=1
 for x in A:
  rr,ii=re(x),im(x);den=mlcm(den,int(rr.q),int(ii.q))
 ar=np.array([[int(re(x)*den) for x in row] for row in A.tolist()],dtype=object)
 ai=np.array([[int(im(x)*den) for x in row] for row in A.tolist()],dtype=object)
 br=np.array([[int(re(x)*10**8) for x in row] for row in B.tolist()],dtype=object)
 bi=np.array([[int(im(x)*10**8) for x in row] for row in B.tolist()],dtype=object)
 tr=br@ar-bi@ai;ti=br@ai+bi@ar
 cr=tr@br.T+ti@bi.T;ci=ti@br.T-tr@bi.T
 # rigorous strict Hermitian diagonal dominance of integer congruence B A B^dagger
 assert np.array_equal(cr,cr.T) and np.array_equal(ci,-ci.T)
 # rational ratio of min slack / max diagonal for compact trace
 minslack=min(cr[i,i]-sum(abs(cr[i,j])+abs(ci[i,j]) for j in range(len(cr)) if i!=j) for i in range(len(cr)))
 maxdiag=max(cr[i,i] for i in range(len(cr)))
 assert minslack>0
 return float(Rational(minslack,maxdiag))
def symex(Y):
 swap=[i*16+k*4+j for i in range(4) for j in range(4) for k in range(4)]
 return (Y+Y.conjugate().T+Y[swap,swap]+Y.conjugate().T[swap,swap])/4
def partialex(Y,Wd,da=4,db=4):
 # trace final db factor
 return Matrix(da*db,da*db,lambda i,j:sum(Y[i*db+x,j*db+x]*Wd[x] for x in range(db)))
def right_ex(Z,q):
 Wd=[1,q,q,q*q];tau=Matrix.diag(*[w/sum(x*x for x in Wd) for w in Wd])
 ZA=Matrix(4,4,lambda a,c:sum(Z[4*a+b,4*c+b]*Wd[b] for b in range(4)))
 term=kp(Z,tau)
 swap=[i*16+k*4+j for i in range(4) for j in range(4) for k in range(4)]
 return term+term[swap,swap]-kp(ZA,tau,tau)
def Rex(u,q):
 kk=int(np.sum(abs(u[:,0])**2))
 R=zeros(16,16)
 for ia,a in enumerate(mat):
  for ib,b in enumerate(mat):
   wv=exactM((a@u@b).T.flatten().reshape(16,1))
   aw=ia.bit_count();bw=ib.bit_count()
   R+=((1-q)**(aw+bw)/(q**bw)/(4*kk))*wv*wv.conjugate().T
 return R
import json,math
certificates=[]
def pack_GQ(A):
 vals=[x.as_real_imag() for x in A]
 den=math.lcm(*(int(a.q) for pair in vals for a in pair))
 return {"shape":[A.rows,A.cols],"den":den,"re":[int(a*den) for a,b in vals],"im":[int(b*den) for a,b in vals]}

qE=Rational(631,1000);q=float(qE)
unseen=set(d);count=0
for kkey in list(d):
 if kkey not in unseen:continue
 u,w=d[kkey];orbit={key(a@u@b) for a in cov for b in cov};unseen-=orbit
 kraus=np.stack([(a@u@b).T.flatten() for a in mat for b in mat],axis=1)
 r=exactrank(kraus);
 if r==16:continue
 RE=Rex(u,qE);R=npq(RE)
 psi=(np.kron(V0,V0)@np.kron(u,u)@V0).T.reshape([4]*5)
 co=[];rho=[];kappa=int(np.sum(np.abs(u[:,0])**2))
 for i in range(1,5):
  for j in range(1,5):
   if i==j:continue
   v=psi.transpose([0,i,j]+[k for k in range(1,5) if k not in [i,j]]).reshape(64,16)
   co.append(v);sv=np.sqrt(np.kron(weights/4,weights/4)/(4*kappa*kappa*12));rho.append((v*sv[None,:])@(v*sv[None,:]).conj().T)
 Y0=sum(rho);cols=np.concatenate(co,axis=1)
 if r==16:
  Y=Y0
  for it in range(5000):
   Z=projPSD(Y,1e-6);Y2=projAffine(2*Z-Y,R,q);Y=Y+Y2-Z
   if it%50==0:
    A=projAffine(Z,R,q)
    if np.linalg.eigvalsh(A)[0]>1e-8:break
  assert np.linalg.eigvalsh(A)[0]>1e-8
  YE=symex(exact_rounded(A))
  res=RE-partialex(YE,[1,qE,qE,qE*qE])
  YE=YE+right_ex(res,qE)
  assert YE==symex(YE) and partialex(YE,[1,qE,qE,qE*qE])==RE
  slack=diagcert(YE)
  print('CERT FULL',w,'slack',slack,flush=True);count+=1;continue
 K=exactM(kraus)
 N=Matrix.hstack(*K.conjugate().T.nullspace()).conjugate().T
 B=kp(N,eye(4));sw=[i*16+k*4+j for i in range(4) for j in range(4) for k in range(4)]
 V=Matrix.hstack(*B.col_join(B[:,sw]).nullspace())
 VI=Matrix(V)
 for j in range(V.cols):
  den=1
  for x in V[:,j]:den=mlcm(den,int(re(x).q),int(im(x).q))
  VI[:,j]=den*V[:,j]
 assert B*VI==zeros(B.rows,VI.cols) and B[:,sw]*VI==zeros(B.rows,VI.cols)
 Wi=npq(VI)
 W,_=np.linalg.qr(Wi);C0=W.conj().T@Y0@W
 print('V rank',w,Wi.shape[1],flush=True)
 A=mapq(W,q);Ai0=np.linalg.pinv(A,rcond=1e-12)
 def affC(C):
  corr=(Ai0@(R.flatten()-A@C.flatten())).reshape(C.shape)
  return (C+C.conj().T+corr+corr.conj().T)/2
 Yc=C0
 for it in range(5000):
  Z=projPSD(Yc,1e-6);Y2=affC(2*Z-Yc);Yc=Yc+Y2-Z
  if it%50==0:
   C=affC(Z)
   if np.linalg.eigvalsh(C)[0]>1e-8:break
 print('proposal',w,it,np.linalg.eigvalsh(C)[0],flush=True)
 assert np.linalg.eigvalsh(C)[0]>1e-8
 RI=W.conj().T@Wi;RIi=np.linalg.inv(RI);CI=RIi@C@RIi.conj().T
 CE=exact_rounded(CI);CE=(CE+CE.conjugate().T)/2
 # use exact q map all ambient rows; integer modular pivot selection at q rational
 Ai=margmat(Wi,np.array([1000000,631000,631000,398161],dtype=np.int64))
 J=pivots(mod(Ai));rows=pivots(mod(Ai[:,J]).T);assert len(J)==r*r and len(rows)==r*r
 AE=exactM(Ai)/2000000
 residual=RE.reshape(256,1)-mult(AE,CE.reshape(CE.rows**2,1))
 sol=mult(inv(AE[rows,J]),residual[rows,:])
 dC=zeros(CE.rows,CE.cols)
 for col,x in zip(J,sol):dC[col//CE.rows,col%CE.rows]=x
 CE=CE+(dC+dC.conjugate().T)/2
 assert mult(AE,CE.reshape(CE.rows**2,1))==RE.reshape(256,1)
 slack=diagcert(CE)
 certificates.append({'word':w,'V':pack_GQ(VI),'H':pack_GQ(CE),'B':pack_GQ(last_B)})
 print('CERT DEF',w,'slack',slack,flush=True);count+=1
print('EXACT ENDPOINT PASS',count,'uncovered',len(unseen),flush=True)

assert count==14 and not unseen
with open('deficient_certificate.json','w') as f:json.dump({'q':[631,1000],'certificates':certificates},f,separators=(',',':'))
