import numpy as np, collections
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
for k in list(d):
 if k not in unseen:continue
 u,w=d[k];orbit={key(a@u@b) for a in cov for b in cov};unseen-=orbit
 # rank exact on Gaussian integer matrices
 kraus=np.stack([(a@u@b).T.flatten() for a in mat for b in mat],axis=1)
 r=exactrank(kraus)
 if r==16:
  # full rank 3-extension interior proof sufficient
  print('FULL',len(orbit),' '.join(w),flush=True);count+=1;continue
 psi=(np.kron(V0,V0)@np.kron(u,u)@V0).T.reshape([4]*5)
 cols=[]
 for i in range(1,5):
  for j in range(1,5):
   if i==j:continue
   cols.append(psi.transpose([0,i,j]+[k for k in range(1,5) if k not in [i,j]]).reshape(64,16))
 cols=np.concatenate(cols,axis=1)
 W=cols[:,pivots(mod(cols))]
 A=margmat(W);J=pivots(mod(A));rk=len(J)
 if rk<r*r:
  a,b=3,1
  v=np.eye(64,dtype=complex)[:,a*16+b*4+b]
  # v in natural marginal support (exact), check basis vector a,b lies in kraus span
  target_vec=np.eye(16,dtype=complex)[:,a*4+b]
  assert exactrank(np.column_stack([kraus,target_vec]))==r
  target=np.outer(target_vec,target_vec.conj()).flatten() # weighting factor irrelevant scalar
  # pick rank-independent columns J, rows R
  AJ=A[:,J];rows=pivots(mod(AJ).T);assert len(rows)==rk
  M=exactM(AJ[rows,:]);y=exactM(target[rows,None])
  sol=DomainMatrix.from_Matrix(M).convert_to(QQ_I).inv().matmul(DomainMatrix.from_Matrix(y).convert_to(QQ_I)).to_Matrix()
  residual=exactM(AJ)*sol-exactM(target[:,None])
  assert all(v==0 for v in residual), 'EXACT CONSISTENCY FAIL'
  print('EXTRA EXACT SOLUTION', 'word',' '.join(w), 'r',r,'map',rk,'W',W.shape[1],flush=True)
  # append product vector, recompute rank
  A=margmat(np.column_stack([W,v]));rk=len(pivots(mod(A)))
 assert rk==r*r
 print('SURJ',len(orbit),'r',r,'rank',rk,'word',' '.join(w),flush=True);count+=1
print("PASS cosets", count, "uncovered",len(unseen),flush=True)
