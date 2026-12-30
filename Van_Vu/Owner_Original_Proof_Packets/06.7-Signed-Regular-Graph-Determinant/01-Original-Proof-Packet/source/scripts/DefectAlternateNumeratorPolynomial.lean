import scripts.DefectActualAlternateNumerator
/-! Explicit quartic old-bond numerator in the actual alternate 4x4
resolvent compression. Its pure-old-block term is exactly the product
of the two old-edge cavity numerators, with a minus sign. -/
noncomputable section
open Matrix
open scoped BigOperators Classical
namespace Vu.DefectAlternateNumeratorPolynomial
open Vu.DefectActualAlternateNumerator
def K (a b p c d q x y r t:ℂ):Matrix (Fin 4) (Fin 4) ℂ:=
  !![a,p,x,r;p,b,t,y;x,t,c,q;r,y,q,d]
def changeEdge (k:ℂ):Matrix (Fin 4) (Fin 4) ℂ:=
  !![0,-1,0,k;-1,0,1,0;0,1,0,-1;k,0,-1,0]
def mat (a b p c d q x y r t k:ℂ):Matrix (Fin 4) (Fin 4) ℂ:=
  !![1-p+k*r,-a+x,p-r,k*a-x;
     -b+k*y,1-p+t,b-y,k*p-t;
     -t+k*q,-x+c,1+t-q,k*x-c;
     -y+k*d,-r+q,y-d,1+k*r-q]
theorem mat_eq (a b p c d q x y r t k:ℂ):
    1+K a b p c d q x y r t*changeEdge k=mat a b p c d q x y r t k:=by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [mat,K,changeEdge,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;> ring
def numerator (a b p c d q x y r t:ℂ):ℂ:=
    -Vu.DefectActualAlternateNumerator.q a b p*Vu.DefectActualAlternateNumerator.q c d q+
    (b*q-d*p+d)*x+(-a*q+a+c*p)*y+(-b*c+p*q-p-q+1)*r+(a*d-p*q)*t+
    b*d*x^2+(2*p*q-p-q-1)*x*y-b*(2*q-1)*x*r-d*(2*p-1)*x*t+
    a*c*y^2-c*(2*p-1)*y*r-a*(2*q-1)*y*t+b*c*r^2+
    (2*p*q-p-q+2)*r*t+a*d*t^2+(r-t)*(x*y-r*t)-(x*y-r*t)^2
def det4 (A:Matrix (Fin 4) (Fin 4) ℂ):ℂ:=
    A 0 0*(A 1 1*(A 2 2*A 3 3-A 2 3*A 3 2)-A 1 2*(A 2 1*A 3 3-A 2 3*A 3 1)+A 1 3*(A 2 1*A 3 2-A 2 2*A 3 1))-
    A 0 1*(A 1 0*(A 2 2*A 3 3-A 2 3*A 3 2)-A 1 2*(A 2 0*A 3 3-A 2 3*A 3 0)+A 1 3*(A 2 0*A 3 2-A 2 2*A 3 0))+
    A 0 2*(A 1 0*(A 2 1*A 3 3-A 2 3*A 3 1)-A 1 1*(A 2 0*A 3 3-A 2 3*A 3 0)+A 1 3*(A 2 0*A 3 1-A 2 1*A 3 0))-
    A 0 3*(A 1 0*(A 2 1*A 3 2-A 2 2*A 3 1)-A 1 1*(A 2 0*A 3 2-A 2 2*A 3 0)+A 1 2*(A 2 0*A 3 1-A 2 1*A 3 0))
def tri (A:Matrix (Fin 4) (Fin 4) ℂ) (i j k:Fin 4):ℂ:=
    A 1 i*A 2 j*A 3 k-A 1 i*A 2 k*A 3 j-A 1 j*A 2 i*A 3 k+
    A 1 j*A 2 k*A 3 i+A 1 k*A 2 i*A 3 j-A 1 k*A 2 j*A 3 i
theorem raw (A:Matrix (Fin 4) (Fin 4) ℂ):A.det=det4 A:=by
  have h0:(A.submatrix Fin.succ (0:Fin 4).succAbove).det=tri A 1 2 3:=by rw [Matrix.det_fin_three];rfl
  have h1:(A.submatrix Fin.succ (1:Fin 4).succAbove).det=tri A 0 2 3:=by rw [Matrix.det_fin_three];rfl
  have h2:(A.submatrix Fin.succ (2:Fin 4).succAbove).det=tri A 0 1 3:=by rw [Matrix.det_fin_three];rfl
  have h3:(A.submatrix Fin.succ (3:Fin 4).succAbove).det=tri A 0 1 2:=by rw [Matrix.det_fin_three];rfl
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change (-1:ℂ)^0*A 0 0*(A.submatrix Fin.succ (0:Fin 4).succAbove).det+
    ((-1:ℂ)^1*A 0 1*(A.submatrix Fin.succ (1:Fin 4).succAbove).det+
      ((-1:ℂ)^2*A 0 2*(A.submatrix Fin.succ (2:Fin 4).succAbove).det+
       (-1:ℂ)^3*A 0 3*(A.submatrix Fin.succ (3:Fin 4).succAbove).det))=_
  rw [h0,h1,h2,h3];unfold tri det4;ring
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem exact_numerator (a b p c d q x y r t:ℂ):
    (1+K a b p c d q x y r t*changeEdge 1).det-
      (1+K a b p c d q x y r t*changeEdge (-1)).det=4*numerator a b p c d q x y r t:=by
  rw [mat_eq,mat_eq,raw,raw]
  simp [det4,mat,numerator,Vu.DefectActualAlternateNumerator.q]
  ring
theorem zero_cross (a b p c d q:ℂ):numerator a b p c d q 0 0 0 0=
   -Vu.DefectActualAlternateNumerator.q a b p*Vu.DefectActualAlternateNumerator.q c d q:=by simp [numerator]
#print axioms mat_eq
#print axioms raw
#print axioms exact_numerator
#print axioms zero_cross
end Vu.DefectAlternateNumeratorPolynomial
