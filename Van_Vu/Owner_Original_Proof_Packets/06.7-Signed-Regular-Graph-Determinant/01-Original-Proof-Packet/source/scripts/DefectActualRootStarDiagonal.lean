import scripts.DefectActualRootSchurComparison
import scripts.DefectActualHYMarkedDeletion
/-! When all selected old roots have been punctured, their old neighbor
matrix is hI up to the quantified Schur error. The distance-two
reference m*h² cancels *only for distinct neighbors of the same root*. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualRootSchurLipschitz Vu.DefectActualRootSchurComparison
namespace Vu.DefectActualRootStarDiagonal
variable {I:Type*} [Fintype I] [DecidableEq I]
def ray (p:I) (t:ℂ) (u:I):ℂ:=if u=p then t else 0
theorem two_rays(m h:ℂ) (hm:m≠0) (p q:I):
    sum3 (ray p (-m*h)) (ray q (-m*h)) (m⁻¹ • (1:M I))=
      if p=q then m*h^2 else 0:=by
  classical
  by_cases hh:p=q
  · subst q
    simp [sum3,ray,Matrix.one_apply,ite_mul,mul_ite,Finset.sum_ite_eq',hm,pow_two,mul_assoc]
  · simp [sum3,ray,Matrix.one_apply,ite_mul,mul_ite,Finset.sum_ite_eq',hh,Ne.symm hh]
variable {N:ℕ}
theorem actual_neighbors (T : Set (Fin N)) (H:M (Fin N)) (hH:H.IsHermitian) (z m h:ℂ) (hz:0<z.im)
    (x y:Fin N) (hx:x∉T) (hy:y∉T) (p q:T) (heq:x=y→p=q) (ε:ℝ)
    (hm:m≠0) (hm₁:‖m‖≤1) (hh₁:‖h‖≤1) (hl:h*(1+m*h)=m)
    (hε:0≤ε) (h1:ε≤1) (hA:∀u v:T,‖green H z u.val v.val-(m • (1:M T)) u v‖≤ε)
    (hs:(Fintype.card T:ℝ)*(‖m⁻¹‖*ε)≤1/2)
    (ha:∀u:T,‖green H z x u.val-ray p (-m*h) u‖≤ε) (hb:∀u:T,‖green H z u.val y-ray q (-m*h) u‖≤ε)
    (hxy:‖green H z x y-(if x=y then m else if p=q then m*h^2 else 0)‖≤ε):
    ‖maskedDeletedGreen H T z x y-(if x=y then h else 0)‖≤loss T m ε:=by
  have hr (v u:T):‖ray v (-m*h) u‖≤1:=by
    by_cases he:u=v
    · simp only [ray,if_pos he,norm_mul,norm_neg];exact (mul_le_mul hm₁ hh₁ (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    · simp [ray,he]
  have hw:=actual T H hH z m hz x y hx hy _ _ _ ε hm hε h1 hA hs ha hb (hr p) (hr q) hxy
  rw [two_rays m h hm] at hw
  by_cases hxy:x=y
  · rw [if_pos hxy,if_pos (heq hxy),show m-m*h^2=h by linear_combination -hl] at hw
    simpa only [if_pos hxy] using hw
  · by_cases hp:p=q <;> simpa [hxy,hp] using hw
#print axioms two_rays
#print axioms actual_neighbors
end Vu.DefectActualRootStarDiagonal
