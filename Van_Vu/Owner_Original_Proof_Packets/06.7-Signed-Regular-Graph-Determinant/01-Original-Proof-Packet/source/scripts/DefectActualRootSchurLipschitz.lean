import scripts.DefectActualRootInverseCap
/-! Deterministic comparison with the *correct* root Schur model.
All inverse bounds are consequences of the old-graph entry estimates;
the residual pays one old ε. Applies to any fixed number of removed roots. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualRootInverseCap
namespace Vu.DefectActualRootSchurLipschitz
variable {I:Type*} [Fintype I] [DecidableEq I]
def budget (I:Type*) [Fintype I] (m:ℂ):ℝ:=2*(Fintype.card I:ℝ)*‖m⁻¹‖

theorem inv_lipschitz (A:M I) (m:ℂ) (ε:ℝ) (hA:IsUnit A) (hm:m≠0) (hε:0≤ε)
    (h:∀i j,‖A i j-(m • (1:M I)) i j‖≤ε) (hs:(Fintype.card I:ℝ)*(‖m⁻¹‖*ε)≤1/2)
    (i j:I):
    ‖(A⁻¹-m⁻¹ • (1:M I)) i j‖≤(Fintype.card I:ℝ)*(‖m⁻¹‖*ε)*budget I m:=by
  have hU:=Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp hA)
  have he : A⁻¹-m⁻¹ • (1:M I)=(m⁻¹ • (m • (1:M I)-A))*A⁻¹:=by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ hm,one_smul,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,hU]
  rw [he,Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _≤∑ _:I,(‖m⁻¹‖*ε)*budget I m:=by
      apply Finset.sum_le_sum;intro k _
      rw [norm_mul,Matrix.smul_apply,smul_eq_mul,norm_mul,Matrix.sub_apply,norm_sub_rev]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (h i k) (norm_nonneg _))
        (inverse_entry A m ε hA hm hε h hs k j) (norm_nonneg _) (by positivity)
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring

def sum3 (a b:I→ℂ) (B:M I):ℂ:=∑u,∑v,a u*B u v*b v
omit [DecidableEq I] in
theorem schur_error (a b a₀ b₀:I→ℂ) (B B₀:M I) (M₀ M₁ δ ε:ℝ)
    (hM₀:0≤M₀) (hM₁:0≤M₁) (hε:0≤ε)
    (ha:∀u,‖a u-a₀ u‖≤ε) (hb:∀u,‖b u-b₀ u‖≤ε)
    (hδ:∀u v,‖B u v-B₀ u v‖≤δ)
    (ha₀:∀u,‖a₀ u‖≤M₀) (hb₁:∀u,‖b u‖≤M₀) (hB:∀u v,‖B u v‖≤M₁)
    (hB₀:∀u v,‖B₀ u v‖≤M₁):
    ‖sum3 a b B-sum3 a₀ b₀ B₀‖≤(Fintype.card I:ℝ)^2*(2*M₀*M₁*ε+M₀^2*δ):=by
  have hp (u v:I):
      ‖a u*B u v*b v-a₀ u*B₀ u v*b₀ v‖≤2*M₀*M₁*ε+M₀^2*δ:=by
    have he:a u*B u v*b v-a₀ u*B₀ u v*b₀ v =
      ((a u-a₀ u)*B u v*b v+a₀ u*(B u v-B₀ u v)*b v)+a₀ u*B₀ u v*(b v-b₀ v):=by ring
    rw [he];refine (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
    simp only [norm_mul]
    have x:=mul_le_mul (mul_le_mul (ha u) (hB u v) (norm_nonneg _) hε) (hb₁ v) (norm_nonneg _) (mul_nonneg hε hM₁)
    have y:=mul_le_mul (mul_le_mul (ha₀ u) (hδ u v) (norm_nonneg _) hM₀) (hb₁ v) (norm_nonneg _)
      (mul_nonneg hM₀ ((norm_nonneg _).trans (hδ u v)))
    have z:=mul_le_mul (mul_le_mul (ha₀ u) (hB₀ u v) (norm_nonneg _) hM₀) (hb v) (norm_nonneg _) (mul_nonneg hM₀ hM₁)
    linarith only [x,y,z]
  unfold sum3
  rw [←Finset.sum_sub_distrib]
  simp_rw [←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun u _=>(norm_sum_le _ _).trans (Finset.sum_le_sum (fun v _=>hp u v)))).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring
#print axioms inv_lipschitz
#print axioms schur_error
end Vu.DefectActualRootSchurLipschitz
