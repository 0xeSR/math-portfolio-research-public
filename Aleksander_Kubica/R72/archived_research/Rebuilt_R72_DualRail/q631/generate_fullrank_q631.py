import numpy as np, collections, json, math, sys
from sympy import Matrix, I as symI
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
def margmat(W):
 n,s=W.shape;assert n==64
 # v_i column shape 4,4,4; trace B2 with weight and trace B1
 A=[]
 for i in range(s):
  for j in range(s):
   a=W[:,i].reshape(4,4,4);b=W[:,j].reshape(4,4,4).conj()
   M=np.einsum('abd,ced,d->abce',a,b,weights)+np.einsum('adb,cde,d->abce',a,b,weights)
   A.append(M.flatten())
 return np.stack(A,axis=1)
unseen=set(d);count=0
from sympy import Rational, zeros, eye, diag
q=Rational(631,1000);qf=float(q)
D=np.diag([1,np.sqrt(qf)]);L=np.array([[0,np.sqrt(1-qf)],[0,0]]);kraus=[np.kron(a,b) for a in [D,L] for b in [D,L]]
def PM(X):
 return X.reshape([4]*6).transpose(0,2,1,3,5,4).reshape(64,64)
wf=np.array([1,qf,qf,qf*qf]);Wf=np.diag(wf);wsum=np.sum(wf*wf)
def adj(Y):
 a=np.kron(Y,Wf);return (a+PM(a))/2
def Marg(X):
 return np.einsum('itjt,t->ij',((X+PM(X))/2).reshape(16,4,16,4),wf)
def proj(X,target):
 delta=target-Marg(X); R=np.einsum('itjt,t->ij',delta.reshape(4,4,4,4),wf)
 return X+adj(2*delta/wsum-np.kron(R,Wf)/(wsum*wsum))
def positive(X,floor):
 val,V=np.linalg.eigh((X+X.conj().T)/2);return (V*np.maximum(val,floor))@V.conj().T
def DM(M):return DomainMatrix.from_Matrix(M).convert_to(QQ_I)
certificates=[]
last_B=None
def pack_GQ(A):
 vals=[x.as_real_imag() for x in A]
 den=math.lcm(*(int(a.q) for pair in vals for a in pair))
 return {"shape":[A.rows,A.cols],"den":den,"re":[int(a*den) for a,b in vals],"im":[int(b*den) for a,b in vals]}
def pd_check(A):
 global last_B
 assert A==A.conjugate().T
 aa=np.array(A.tolist(),complex)
 L=np.linalg.cholesky(aa);invL=np.linalg.inv(L)
 den=10**8
 B=Matrix(invL.shape[0],invL.shape[1],lambda i,j:(int(round(invL[i,j].real*den))+symI*int(round(invL[i,j].imag*den)))/Rational(den))
 last_B=B
 C=DM(B).matmul(DM(A)).matmul(DM(B.conjugate().T)).to_Matrix()
 assert C==C.conjugate().T
 mins=[]
 for i in range(C.rows):
  bound=C[i,i]-sum(abs(C[i,j].as_real_imag()[0])+abs(C[i,j].as_real_imag()[1]) for j in range(C.cols) if i!=j)
  if bound<=0:return False,i
  mins.append(bound)
 return True, min(mins)
ws=[1,q,q,q*q];wSum=sum(v*v for v in ws)
perm=[16*a+4*c+b for a in range(4) for b in range(4) for c in range(4)]
def SWAPM(Y):return Y[perm,perm]
def EqMarg(Y):
 # assumes swapped symmetric, explicit weighted trace B2
 return Matrix(16,16,lambda i,j: sum(ws[t]*Y[4*i+t,4*j+t] for t in range(4)))
def EqAdj(Z):
 Zk=Matrix(64,64,lambda i,j: Z[i//4,j//4]*ws[i%4] if i%4==j%4 else 0)
 return (Zk+SWAPM(Zk))/2
def TrWeighted(Z):
 return Matrix(4,4,lambda i,j: sum(ws[t]*Z[4*i+t,4*j+t] for t in range(4)))
def EqProj(Y,target):
 delta=target-EqMarg(Y); R=TrWeighted(delta)
 Z=(2/wSum)*delta-Matrix(16,16,lambda i,j:R[i//4,j//4]*ws[i%4] if i%4==j%4 else 0)/wSum**2
 return Y+EqAdj(Z)
for k in list(d):
 if k not in unseen:continue
 ustar,w=d[k];orbit={key(a@ustar@b) for a in cov for b in cov};unseen-=orbit
 s=np.stack([(a@ustar@b).T.flatten() for a in mat for b in mat],axis=1)
 r=exactrank(s)
 if r<16:continue
 Mnorm=int(np.sum(abs(ustar[:,0])**2));u=ustar/np.sqrt(Mnorm)
 targetR=zeros(16,16)
 for ia,a in enumerate(mat):
  for ib,b in enumerate(mat):
   wv=exactM((a@ustar@b).T.flatten().reshape(16,1))
   aw=ia.bit_count();bw=ib.bit_count()
   targetR+=((1-q)**(aw+bw)/(q**bw)/(4*Mnorm))*wv*wv.conjugate().T
 target=np.array(targetR.tolist(),complex)
 V0=np.array([[int((j&k)==0 and (j|k)==x) for x in range(4)] for j in range(4) for k in range(4)],complex)
 psi=(np.kron(V0,V0)@np.kron(ustar,ustar)@V0).T.reshape([4]*5)
 wh=np.array([1/(48*Mnorm*Mnorm*2**((j//4).bit_count()+(j%4).bit_count())) for j in range(16)])
 X=np.zeros((64,64),complex)
 for i in range(1,5):
  for j in range(1,5):
   if i==j:continue
   a=psi.transpose([0,i,j]+[k for k in range(1,5) if k not in [i,j]]).reshape(64,16);X+=(a*wh)@a.conj().T
 for i in range(10000):
  if i%50==0:
   Y=proj(positive(X,1e-6),target)
   if np.linalg.eigvalsh(Y).min()>1e-7:X=Y;break
  P=positive(X,1e-6); X=X+proj(2*P-X,target)-P
 X=proj(positive(X,1e-6),target)
 print('NUMERIC', 'word',' '.join(w),'iter',i,'min',np.linalg.eigvalsh(X).min(),'res',np.linalg.norm(Marg(X)-target),flush=True)
 assert np.linalg.eigvalsh(X).min()>1e-9
 Y=X
 den=10**12
 YR=Matrix(64,64,lambda i,j:(int(round(Y[i,j].real*den))+symI*int(round(Y[i,j].imag*den)))/Rational(den))
 YR=(YR+YR.conjugate().T+SWAPM(YR)+SWAPM(YR.conjugate().T))/4
 YR=EqProj(YR,targetR)
 assert EqMarg(YR)==targetR, 'FULL EXACT MARGINAL FAIL'
 assert YR==SWAPM(YR), 'SWAP FAIL'
 ok,piv=pd_check(YR);assert ok
 print('EXACT PSD PASS', 'word',' '.join(w),'pivot',float(piv),flush=True)
 certificates.append({"word":w,"YR":pack_GQ(YR),"B":pack_GQ(last_B)})
 count+=1
print('PASS full rank cases',count)
assert count==18
if len(sys.argv)>1:
 with open(sys.argv[1],"w") as f:
  json.dump({"q":[int(q.p),int(q.q)],"certificates":certificates},f,separators=(",",":"))
 print("WROTE",sys.argv[1])
