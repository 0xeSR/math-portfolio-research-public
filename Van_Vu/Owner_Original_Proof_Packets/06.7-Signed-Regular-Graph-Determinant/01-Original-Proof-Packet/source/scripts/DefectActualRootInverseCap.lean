import scripts.DefectActualPunctureWard
import scripts.DefectActualEntryCap
/-! The physical inverse root block is controlled by old regular-graph
entries alone. Paired with the independent remote endpoint average this
removes all unknown physical-minor inverse assumptions from the double
Ward gain. -/
noncomputable section
open LocalLaw Matrix
open scoped BigOperators Classical
open Vu.DefectActualPunctureWard Vu.DefectActualEntryCap Vu.DefectActualEdgeWard
  Vu.DefectActualRegularSwitchLaw Vu.DefectActualSpectralLog Vu.DefectOrientedCovariance
namespace Vu.DefectActualRootInverseCap
variable {N d : ℕ}
theorem inverse_entry {I : Type*} [Fintype I] [DecidableEq I] (A:M I) (m : ℂ) (ε : ℝ)
    (hu : IsUnit A) (hm : m≠0) (_hε : 0≤ε) (he : ∀i j,‖A i j-(m • (1:M I)) i j‖≤ε)
    (hsmall : (Fintype.card I:ℝ)*(‖m⁻¹‖*ε)≤1/2) (i j : I):
    ‖A⁻¹ i j‖≤2*(Fintype.card I:ℝ)*‖m⁻¹‖:=by
  let Z:=1-m⁻¹ • A
  have hA : A*A⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have law : A⁻¹=m⁻¹ • (1:M I)+Z*A⁻¹:=by
    unfold Z;rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,hA];abel
  have hU (k:I):‖(m⁻¹ • (1:M I)) k j‖≤‖m⁻¹‖:=by
    by_cases h:k=j <;> simp [Matrix.one_apply,h]
  have hZ (k l:I):‖Z k l‖≤‖m⁻¹‖*ε:=by
    have hz : Z= -(m⁻¹ • (A-m • (1:M I))):=by
      unfold Z;rw [smul_sub,smul_smul,inv_mul_cancel₀ hm,one_smul];abel
    rw [hz,Matrix.neg_apply,norm_neg,Matrix.smul_apply,smul_eq_mul,norm_mul,Matrix.sub_apply]
    exact mul_le_mul_of_nonneg_left (he _ _) (norm_nonneg _)
  exact mass_bound A⁻¹ (m⁻¹ • (1:M I)) Z law i j ‖m⁻¹‖ (‖m⁻¹‖*ε) hU hZ hsmall

theorem principal_unit (T : Set (Fin N)) (H : M (Fin N)) (hH : H.IsHermitian)
    (z : ℂ) (hz : 0<z.im):
    IsUnit ((green H z).submatrix (Subtype.val : T→Fin N) (Subtype.val : T→Fin N)):=by
  have hD:=principal_spectralMatrix_isUnit H hH z hz (Subtype.val : (Tᶜ : Set (Fin N))→Fin N) Subtype.val_injective
  exact retained_principal_inverse_isUnit T (spectralMatrix H z) (spectralMatrix_isUnit H hH z hz) hD

theorem actual_root_puncture (g : Vu.DefectUniformGraphEndpoint.RegularGraph N d) (hd : 0<d)
    (T : Set (Fin N)) (z m : ℂ) (hz : 0<z.im) (hm : m≠0) (ε : ℝ) (hε : 0≤ε)
    (he : ∀u v:T,‖green (g.val.adjMatrix ℂ) z u.val v.val-(if u=v then m else 0)‖≤ε)
    (hsmall : (Fintype.card T:ℝ)*(‖m⁻¹‖*ε)≤1/2) (i j : Bool):
    let H:=g.val.adjMatrix ℂ
    (𝔼 e : OrientedEdge g,𝔼 f : OrientedEdge g,
      ‖green H z (endpoint i e.1 e.2.val) (endpoint j f.1 f.2.val)-
        maskedDeletedGreen H T z (endpoint i e.1 e.2.val) (endpoint j f.1 f.2.val)‖^2)≤
      (Fintype.card (T×T):ℝ)^2*(2*(Fintype.card T:ℝ)*‖m⁻¹‖)^2*((‖m‖+ε)/z.im)^2/(N:ℝ)/(N:ℝ):=by
  dsimp only
  apply actual_iid_puncture g hd T z hz _ _ (by positivity) (by positivity) _ _ i j
  · intro u v
    apply inverse_entry _ m ε (principal_unit T _ (shifted_adjacency_hermitian g) z hz) hm hε _ hsmall
    intro x y
    simpa [Matrix.one_apply] using he x y
  · intro u
    have hh:=he u u
    rw [if_pos rfl] at hh
    have htri:=norm_add_le (green (g.val.adjMatrix ℂ) z u.val u.val-m) m
    rw [sub_add_cancel] at htri
    exact (Complex.im_le_norm _).trans (htri.trans ((add_le_add_right hh _).trans_eq (add_comm _ _)))
#print axioms inverse_entry
#print axioms principal_unit
#print axioms actual_root_puncture
end Vu.DefectActualRootInverseCap
