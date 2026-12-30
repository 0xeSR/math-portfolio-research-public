import scripts.DefectAlternateNumeratorPolynomial
/-! Explicit first and second directional jets of the alternate nonlinear
old-edge numerator. The identity is global in the direction; it is not
an interchange of an infinite Taylor series with graph expectation. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectAlternateNumeratorPolynomial
namespace Vu.DefectAlternateNumeratorJet
abbrev X:=Fin 10→ℂ
def l (m p a b j:ℂ):ℂ:=m*(a+b)+(1-2*p)*j
def q2 (a b j:ℂ):ℂ:=a*b-j^2
def n1 (m p:ℂ) (v:X):ℂ:=
    m*(v 6+v 7)+(-m^2+p^2-2*p+1)*v 8+(m^2-p^2)*v 9
def n2 (m p:ℂ) (v:X):ℂ:=
    -l m p (v 0) (v 1) (v 2)*l m p (v 3) (v 4) (v 5)+
    (p*v 1+(1-p)*v 4+m*(v 5-v 2))*v 6+((1-p)*v 0+p*v 3+m*(v 2-v 5))*v 7+
    (-m*(v 1+v 3)+(p-1)*(v 2+v 5))*v 8+(m*(v 0+v 4)-p*(v 2+v 5))*v 9+
    m^2*((v 6)^2+(v 7)^2+(v 8)^2+(v 9)^2)+
    (2*p^2-2*p-1)*v 6*v 7+(2*p^2-2*p+2)*v 8*v 9-
    m*(2*p-1)*(v 6*v 8+v 6*v 9+v 7*v 8+v 7*v 9)
def d1 (m p:ℂ) (v:X):ℂ:=
    2*(1-2*p)*(-v 2-v 5+v 8+v 9)-2*m*(v 0+v 3+v 1+v 4-2*v 6-2*v 7)
def d2 (v:X):ℂ:=(-v 2-v 5+v 8+v 9)^2-(v 0+v 3-2*v 6)*(v 1+v 4-2*v 7)
def den (m p θ:ℂ) (v:X):ℂ:=(1-(p+θ*v 2)-(p+θ*v 5)+θ*v 8+θ*v 9)^2-
    ((m+θ*v 0)+(m+θ*v 3)-2*θ*v 6)*((m+θ*v 1)+(m+θ*v 4)-2*θ*v 7)
def num (m p θ:ℂ) (v:X):ℂ:=numerator (m+θ*v 0) (m+θ*v 1) (p+θ*v 2)
    (m+θ*v 3) (m+θ*v 4) (p+θ*v 5) (θ*v 6) (θ*v 7) (θ*v 8) (θ*v 9)
def diff (m p θ:ℂ) (v:X):ℂ:=num m p θ v-θ*n1 m p v-θ^2*n2 m p v
theorem q_expand (m p θ a b j:ℂ) (h:Vu.DefectActualAlternateNumerator.q m m p=0):
    Vu.DefectActualAlternateNumerator.q (m+θ*a) (m+θ*b) (p+θ*j)=θ*l m p a b j+θ^2*q2 a b j:=by
  unfold Vu.DefectActualAlternateNumerator.q at h ⊢;unfold l q2;linear_combination h
theorem den_expand (m p θ:ℂ) (v:X) (h:Vu.DefectActualAlternateNumerator.q m m p=0):
    den m p θ v=1+θ*d1 m p v+θ^2*d2 v:=by
  unfold Vu.DefectActualAlternateNumerator.q at h;unfold den d1 d2;linear_combination -4*h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 10000 in
theorem cubic (m p θ:ℂ) (v:X) (h:Vu.DefectActualAlternateNumerator.q m m p=0):
    2*diff m p θ v=θ^3*((1+θ)*diff m p 1 v+(θ-1)*diff m p (-1) v):=by
  unfold diff num numerator
  simp only [q_expand m p _ _ _ _ h]
  unfold n1 n2 l q2
  ring
def jet (m p θ:ℂ) (v:X):ℂ:=θ*n1 m p v+θ^2*(n2 m p v-d1 m p v*n1 m p v)
def residue (m p θ:ℂ) (v:X):ℂ:=((1+θ)*diff m p 1 v+(θ-1)*diff m p (-1) v)/2-
  d1 m p v*(n2 m p v-d1 m p v*n1 m p v)-d2 v*n1 m p v-θ*d2 v*(n2 m p v-d1 m p v*n1 m p v)
theorem exact_residue (m p θ:ℂ) (v:X) (h:Vu.DefectActualAlternateNumerator.q m m p=0):
    num m p θ v-den m p θ v*jet m p θ v=θ^3*residue m p θ v:=by
  have hh:=cubic m p θ v h
  unfold diff at hh
  rw [den_expand m p θ v h];unfold jet residue diff
  linear_combination hh/2
#print axioms q_expand
#print axioms den_expand
#print axioms cubic
#print axioms exact_residue
end Vu.DefectAlternateNumeratorJet
