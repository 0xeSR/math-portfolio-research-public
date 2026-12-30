import Std
namespace VuLocalContrast
open Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 25000000
set_option maxRecDepth 12000
variable {K:Type} [CommRing K]
abbrev M4 (K:Type):=Fin 4→Fin 4→K

def row4 (a b c d:K)(i:Fin 4):K:=
  if i=0 then a else if i=1 then b else if i=2 then c else d

def mat4 (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33:K):M4 K :=
  fun i j=>if i=0 then row4 a00 a01 a02 a03 j
    else if i=1 then row4 a10 a11 a12 a13 j
    else if i=2 then row4 a20 a21 a22 a23 j
    else row4 a30 a31 a32 a33 j

def add4 (A B:M4 K):M4 K:=fun i j=>A i j+B i j
def mul4 (A B:M4 K):M4 K:=fun i j=>
  A i 0*B 0 j+A i 1*B 1 j+A i 2*B 2 j+A i 3*B 3 j
def eye4 : M4 K:=fun i j=>if i=j then 1 else 0

def old (a b p c d q x y r t:K):M4 K:=
  mat4 a p x r p b t y x t c q r y q d

def change (k:K):M4 K:=
  mat4 0 (-1) 0 k (-1) 0 1 0 0 1 0 (-1) k 0 (-1) 0

def localMat (a b p c d q x y r t k:K):M4 K:=
  mat4 (1-p+k*r) (-a+x) (p-r) (k*a-x)
    (-b+k*y) (1-p+t) (b-y) (k*p-t)
    (-t+k*q) (-x+c) (1+t-q) (k*x-c)
    (-y+k*d) (-r+q) (y-d) (1+k*r-q)

theorem fin4_cases (i:Fin 4):i=0∨i=1∨i=2∨i=3 := by decide +revert
theorem compression (a b p c d q x y r t k:K):
    add4 eye4 (mul4 (old a b p c d q x y r t) (change k))=
      localMat a b p c d q x y r t k := by
  funext i j
  rcases fin4_cases i with rfl|rfl|rfl|rfl <;>
    rcases fin4_cases j with rfl|rfl|rfl|rfl <;>
    simp [add4,mul4,eye4,old,change,localMat,mat4,row4] <;> grind

def det4 (A:M4 K):K:=
  A 0 0*(A 1 1*(A 2 2*A 3 3-A 2 3*A 3 2)-A 1 2*(A 2 1*A 3 3-A 2 3*A 3 1)+A 1 3*(A 2 1*A 3 2-A 2 2*A 3 1))-
  A 0 1*(A 1 0*(A 2 2*A 3 3-A 2 3*A 3 2)-A 1 2*(A 2 0*A 3 3-A 2 3*A 3 0)+A 1 3*(A 2 0*A 3 2-A 2 2*A 3 0))+
  A 0 2*(A 1 0*(A 2 1*A 3 3-A 2 3*A 3 1)-A 1 1*(A 2 0*A 3 3-A 2 3*A 3 0)+A 1 3*(A 2 0*A 3 1-A 2 1*A 3 0))-
  A 0 3*(A 1 0*(A 2 1*A 3 2-A 2 2*A 3 1)-A 1 1*(A 2 0*A 3 2-A 2 2*A 3 0)+A 1 2*(A 2 0*A 3 1-A 2 1*A 3 0))

def cavity (a b p:K):K:=(1-p)*p+a*b
def num (a b p c d q x y r t:K):K:=
  -cavity a b p*cavity c d q+
  (b*q-d*p+d)*x+(-a*q+a+c*p)*y+(-b*c+p*q-p-q+1)*r+(a*d-p*q)*t+
  b*d*x^2+(2*p*q-p-q-1)*x*y-b*(2*q-1)*x*r-d*(2*p-1)*x*t+
  a*c*y^2-c*(2*p-1)*y*r-a*(2*q-1)*y*t+b*c*r^2+
  (2*p*q-p-q+2)*r*t+a*d*t^2+(r-t)*(x*y-r*t)-(x*y-r*t)^2

def den (a b p c d q x y r t:K):K:=
  (1-p-q+r+t)^2-(a+c-2*x)*(b+d-2*y)

theorem exact_contrast (a b p c d q x y r t:K):
    det4 (add4 eye4 (mul4 (old a b p c d q x y r t) (change 1)))-
      det4 (add4 eye4 (mul4 (old a b p c d q x y r t) (change (-1)))) =
        4*num a b p c d q x y r t := by
  rw [compression,compression]
  simp [det4,localMat,mat4,row4,num,cavity]
  grind

theorem exact_denominator (a b p c d q x y r t:K):
    det4 (add4 eye4 (mul4 (old a b p c d q x y r t) (change 1)))=
      den a b p c d q x y r t := by
  rw [compression]
  simp [det4,localMat,mat4,row4,den]
  grind

theorem zero_cross (a b p c d q:K):num a b p c d q 0 0 0 0=
    -cavity a b p*cavity c d q := by
  simp [num]
  grind

abbrev V10 (K:Type):=Fin 10→K
def linearQ (m p a b j:K):K:=m*(a+b)+(1-2*p)*j
def quadQ (a b j:K):K:=a*b-j^2
def N1 (m p:K)(v:V10 K):K:=
    m*(v 6+v 7)+(-m^2+p^2-2*p+1)*v 8+(m^2-p^2)*v 9
def N2 (m p:K)(v:V10 K):K:=
    -linearQ m p (v 0) (v 1) (v 2)*linearQ m p (v 3) (v 4) (v 5)+
    (p*v 1+(1-p)*v 4+m*(v 5-v 2))*v 6+((1-p)*v 0+p*v 3+m*(v 2-v 5))*v 7+
    (-m*(v 1+v 3)+(p-1)*(v 2+v 5))*v 8+(m*(v 0+v 4)-p*(v 2+v 5))*v 9+
    m^2*((v 6)^2+(v 7)^2+(v 8)^2+(v 9)^2)+
    (2*p^2-2*p-1)*v 6*v 7+(2*p^2-2*p+2)*v 8*v 9-
    m*(2*p-1)*(v 6*v 8+v 6*v 9+v 7*v 8+v 7*v 9)
def D1 (m p:K)(v:V10 K):K:=
    2*(1-2*p)*(-v 2-v 5+v 8+v 9)-2*m*(v 0+v 3+v 1+v 4-2*v 6-2*v 7)
def D2 (v:V10 K):K:=
    (-v 2-v 5+v 8+v 9)^2-(v 0+v 3-2*v 6)*(v 1+v 4-2*v 7)

def numDir (m p θ:K)(v:V10 K):K:=
  num (m+θ*v 0) (m+θ*v 1) (p+θ*v 2) (m+θ*v 3) (m+θ*v 4) (p+θ*v 5)
    (θ*v 6) (θ*v 7) (θ*v 8) (θ*v 9)
def denDir (m p θ:K)(v:V10 K):K:=
  den (m+θ*v 0) (m+θ*v 1) (p+θ*v 2) (m+θ*v 3) (m+θ*v 4) (p+θ*v 5)
    (θ*v 6) (θ*v 7) (θ*v 8) (θ*v 9)

def diff (m p θ:K)(v:V10 K):K:=numDir m p θ v-θ*N1 m p v-θ^2*N2 m p v

theorem q_expand (m p θ a b j:K)(h:cavity m m p=0):
    cavity (m+θ*a) (m+θ*b) (p+θ*j)=θ*linearQ m p a b j+θ^2*quadQ a b j := by
  unfold cavity at *
  unfold linearQ quadQ
  grind

theorem den_expand (m p θ:K)(v:V10 K)(h:cavity m m p=0):
    denDir m p θ v=1+θ*D1 m p v+θ^2*D2 v := by
  unfold denDir den D1 D2
  unfold cavity at h
  grind

theorem cubic_interp (m p θ:K)(v:V10 K)(h:cavity m m p=0):
    2*diff m p θ v=θ^3*((1+θ)*diff m p 1 v+(θ-1)*diff m p (-1) v) := by
  unfold diff numDir num
  simp only [q_expand m p _ _ _ _ h]
  unfold N1 N2 linearQ quadQ
  grind

def jet (m p θ:K)(v:V10 K):K:=
  θ*N1 m p v+θ^2*(N2 m p v-D1 m p v*N1 m p v)

def residual2 (m p θ:K)(v:V10 K):K:=
  ((1+θ)*diff m p 1 v+(θ-1)*diff m p (-1) v)
  -2*D1 m p v*(N2 m p v-D1 m p v*N1 m p v)
  -2*D2 v*N1 m p v-2*θ*D2 v*(N2 m p v-D1 m p v*N1 m p v)

theorem exact_residue_cleared (m p θ:K)(v:V10 K)(h:cavity m m p=0):
    2*(numDir m p θ v-denDir m p θ v*jet m p θ v)=θ^3*residual2 m p θ v := by
  have hh:=cubic_interp m p θ v h
  unfold diff at hh
  rw [den_expand m p θ v h]
  unfold jet residual2 diff
  grind

#print axioms q_expand
#print axioms den_expand
#print axioms cubic_interp
#print axioms exact_residue_cleared
def signPatched (U L:M4 K):M4 K :=
  fun i j=>if j=0 then U i 0-2*mul4 U L i 3
    else if j=3 then U i 3-2*mul4 U L i 0 else U i j

theorem det_signPatched (U L:M4 K):
    det4 (signPatched U L)=det4 U*
      ((1-2*L 0 3)*(1-2*L 3 0)-4*L 0 0*L 3 3) := by
  simp [det4,signPatched,mul4]
  grind

def forward (A:M4 K):M4 K:=add4 eye4 (mul4 A (change 1))
def backward (A:M4 K):M4 K:=add4 eye4 (mul4 A (change (-1)))

theorem patched_eq (A L:M4 K)(h:mul4 (forward A) L=A):
    signPatched (forward A) L=backward A := by
  unfold signPatched
  rw [h]
  funext i j
  rcases fin4_cases j with rfl|rfl|rfl|rfl <;>
    simp [forward,backward,add4,mul4,change,mat4,row4] <;> grind

theorem local_transfer_cleared (a b p c d q x y r t:K)(L:M4 K)
    (h:mul4 (forward (old a b p c d q x y r t)) L=old a b p c d q x y r t)
    (hs:L 3 0=L 0 3):
    4*num a b p c d q x y r t=
      4*den a b p c d q x y r t*cavity (L 0 0) (L 3 3) (L 0 3) := by
  let A:=old a b p c d q x y r t
  have h1:det4 (forward A)-det4 (backward A)=4*num a b p c d q x y r t:=
    exact_contrast a b p c d q x y r t
  have h2:det4 (forward A)=den a b p c d q x y r t:=
    exact_denominator a b p c d q x y r t
  have h3:=det_signPatched (forward A) L
  rw [patched_eq A L h,hs,h2] at h3
  unfold cavity
  grind

section Field
variable {F:Type} [Field F]
theorem local_transfer (a b p c d q x y r t:F)(L:M4 F)
    (h:mul4 (forward (old a b p c d q x y r t)) L=old a b p c d q x y r t)
    (hs:L 3 0=L 0 3)(h4:(4:F)≠0)(hd:den a b p c d q x y r t≠0):
    num a b p c d q x y r t/den a b p c d q x y r t=
      cavity (L 0 0) (L 3 3) (L 0 3) := by
  have hh:=local_transfer_cleared a b p c d q x y r t L h hs
  have hfour:(4:F)*(4:F)⁻¹=1:=Field.mul_inv_cancel h4
  have hden:den a b p c d q x y r t*(den a b p c d q x y r t)⁻¹=1:=Field.mul_inv_cancel hd
  have hcancel:=congrArg (fun u:F=>u*(4:F)⁻¹) hh
  have he:num a b p c d q x y r t=den a b p c d q x y r t*cavity (L 0 0) (L 3 3) (L 0 3):=by grind
  rw [he]
  grind

theorem exact_rational_jet (m p θ:F)(v:V10 F)(h:cavity m m p=0)
    (h2:(2:F)≠0)(hd:denDir m p θ v≠0):
    numDir m p θ v/denDir m p θ v=
      jet m p θ v+θ^3*residual2 m p θ v/(2*denDir m p θ v) := by
  have hh:=exact_residue_cleared m p θ v h
  have hc:(2:F)*denDir m p θ v≠0:=by grind
  have htwo:(2:F)*(2:F)⁻¹=1:=Field.mul_inv_cancel h2
  have hden:denDir m p θ v*(denDir m p θ v)⁻¹=1:=Field.mul_inv_cancel hd
  have hprod:((2:F)*denDir m p θ v)*((2:F)*denDir m p θ v)⁻¹=1:=Field.mul_inv_cancel hc
  have hmul:=congrArg (fun u:F=>u*((2:F)*denDir m p θ v)⁻¹) hh
  grind
end Field

#print axioms local_transfer
#print axioms exact_rational_jet
#print axioms det_signPatched
#print axioms exact_contrast
#print axioms exact_denominator
#print axioms zero_cross
end VuLocalContrast

