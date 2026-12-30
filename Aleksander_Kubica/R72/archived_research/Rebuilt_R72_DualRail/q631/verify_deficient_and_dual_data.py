import numpy as np, collections, json, sys
from sympy import Matrix, I as symI, Rational, zeros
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

def DM(A):return DomainMatrix.from_Matrix(A).convert_to(QQ_I)
def unpack(o):
 r,c=o['shape']; den=int(o['den']); assert den>0
 assert len(o['re'])==len(o['im'])==r*c
 return Matrix(r,c,[(int(a)+symI*int(b))/Rational(den) for a,b in zip(o['re'],o['im'])])

# Independent exact data-only replay of deficient and dual certificates.
# No numerical candidate generation or spectral floating acceptance.
def mult(A,B): return DM(A).matmul(DM(B)).to_Matrix()
def check_pd(A,B):
 assert A.shape==B.shape and A==A.conjugate().T
 C=mult(mult(B,A),B.conjugate().T)
 assert C==C.conjugate().T
 for i in range(C.rows):
  assert C[i,i]>sum(abs(C[i,j].as_real_imag()[0])+abs(C[i,j].as_real_imag()[1]) for j in range(C.cols) if i!=j)
def op_word(w):
 u=np.eye(4,dtype=complex)
 for name in w:u=norm(gens[names.index(name)]@u)
 assert key(u) in d
 return u
def filtered_target(u,q):
 Mnorm=int(np.sum(abs(u[:,0])**2));target=zeros(16,16)
 for ia,a in enumerate(mat):
  for ib,b in enumerate(mat):
   v=exactM((a@u@b).T.flatten().reshape(16,1));aw=ia.bit_count();bw=ib.bit_count()
   target+=((1-q)**(aw+bw)/(q**bw)/(4*Mnorm))*v*v.conjugate().T
 return target
perm=[16*a+4*c+b for a in range(4) for b in range(4) for c in range(4)]
def swap(Y):return Y[perm,perm]
def marginal(Y,q):
 ws=[1,q,q,q*q];Y=(Y+swap(Y))/2
 return Matrix(16,16,lambda i,j:sum(ws[t]*Y[4*i+t,4*j+t] for t in range(4)))
def adjoint(Z,q):
 ws=[1,q,q,q*q]
 Zk=Matrix(64,64,lambda i,j:Z[i//4,j//4]*ws[i%4] if i%4==j%4 else 0)
 return (Zk+swap(Zk))/2
full=json.load(open('fullrank_certificate.json'))
covered=set()
for cert in full['certificates']:
 u=op_word(cert['word']);orbit={key(a@u@b) for a in cov for b in cov};assert not covered.intersection(orbit);covered|=orbit
 assert exactrank(np.stack([(a@u@b).T.flatten() for a in mat for b in mat],axis=1))==16
assert len(covered)==8640
F=json.load(open('deficient_certificate.json'));q=Rational(*F['q']);assert q==Rational(631,1000)
for cert in F['certificates']:
 u=op_word(cert['word']);orbit={key(a@u@b) for a in cov for b in cov};assert not covered.intersection(orbit);covered|=orbit
 assert exactrank(np.stack([(a@u@b).T.flatten() for a in mat for b in mat],axis=1))<16
 V,H,B=(unpack(cert[x]) for x in ['V','H','B'])
 assert V.rows==64 and V.cols==H.rows==H.cols==B.rows==B.cols
 check_pd(H,B)
 Y=mult(mult(V,H),V.conjugate().T)
 assert Y==Y.conjugate().T
 assert marginal(Y,q)==filtered_target(u,q)
 print('DATA-ONLY DEFICIENT EXACT PASS',' '.join(cert['word']),flush=True)
assert len(F['certificates'])==14 and len(covered)==len(d)==11520
print('ALL 14 DEFICIENT CERTIFICATES PASS, ALL 32 CLASSES COVERED',flush=True)
D=json.load(open('dual_certificate.json'));q=Rational(*D['q']);assert q==Rational(1263,2000)
u=op_word(D['word']);Z=unpack(D['Z']);B=unpack(D['B']);assert Z.shape==(16,16) and Z==Z.conjugate().T
check_pd(adjoint(Z,q),B)
ex=(Z*filtered_target(u,q)).trace().expand();assert ex.as_real_imag()[1]==0 and ex<0
print('DATA-ONLY DUAL EXACT PASS, EXPECTATION NEGATIVE',flush=True)
