import scripts.DefectActualMeanBondInverse
import scripts.DefectActualBondGraphIdentity
import scripts.DefectActualVariableBlockJet
/-! Recover the original graph edge block from its true bond-deleted
diagonal/offdiagonal variances. No stochastic old-edge entry variance is
assumed; the actual stability factor contains only bounded ORIGINAL
entries and the deterministic tree matrix. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualPairedCompletion
  Vu.DefectActualPairedLipschitz Vu.DefectActualVariableBlockJet Vu.DefectActualRegularSwitchLaw
  Vu.DefectActualCappedEdgeMoment Vu.DefectActualOldMarkedCavity Vu.DefectActualHYMarkedDeletion
  Vu.DefectActualTreeCavityNormalization Vu.DefectKestenMcKayCavityGlue
namespace Vu.DefectActualBondReinsertionVariance
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
local notation "Iₑ" => I 1
local notation "Jₑ" => (Vu.DefectActualPairedEntryCap.J:M Iₑ)
def errSum (D:M Iₑ) (h:ℂ):ℝ:=∑i,∑j,‖(D-h • (1:M Iₑ)) i j‖^2
theorem exact_back (D K:M Iₑ) (m h:ℂ) (ht:h*(1+m*h)=m) (hD:D=K+K*Jₑ*D):
    K-K₀ m h=(1-K*Jₑ)*(D-h • (1:M Iₑ))*(1-Jₑ*K₀ m h):=by
  let D₀:=h • (1:M Iₑ)
  let Kₜ:M Iₑ:=K₀ m h
  have hi:(1-K*Jₑ)*D=K:=by rw [Matrix.sub_mul,Matrix.one_mul];exact sub_eq_of_eq_add hD
  have ht':(T h*Kₜ:M Iₑ)=D₀:=tree_image m h ht
  have hc:D₀*(1-Jₑ*Kₜ)=Kₜ:=by
    unfold T at ht'
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul] at ht'
    change h • (1:M Iₑ)*(1-Jₑ*Kₜ)=Kₜ
    rw [Matrix.smul_mul,Matrix.one_mul,smul_sub]
    change D₀-h • (Jₑ*Kₜ)=Kₜ;rw [←ht'];abel
  change K-Kₜ=(1-K*Jₑ)*(D-D₀)*(1-Jₑ*Kₜ)
  rw [Matrix.mul_sub (1-K*Jₑ) D D₀,hi,Matrix.sub_mul,Matrix.mul_assoc (1-K*Jₑ) D₀,hc];noncomm_ring
theorem block (D K:M Iₑ) (m h:ℂ) (ht:h*(1+m*h)=m) (hm:‖m‖≤1) (hh:‖h‖≤1)
    (hD:D=K+K*Jₑ*D) (B:ℝ) (hB:0≤B) (hK:∀i j,‖K i j‖≤B) (i j:Iₑ):
    ‖(K-K₀ m h:M Iₑ) i j‖^2≤4096*(1+B)^2*errSum D h:=by
  let P:M Iₑ:=1-K*Jₑ;let Q:M Iₑ:=1-Jₑ*K₀ m h;let W:=D-h • (1:M Iₑ)
  have hcard:(Fintype.card Iₑ:ℝ)=2:=by norm_num [I,Fintype.card_prod]
  have hone(a b:Iₑ):‖(1:M Iₑ) a b‖≤1:=by simp [Matrix.one_apply];split <;> simp
  have hP:mass P≤4*(1+B):=by
    have h:=bounded_mass P (1+B) (fun a b=>show ‖(1:M Iₑ) a b-(K*Jₑ:M Iₑ) a b‖≤1+B by rw [mul_J];exact (norm_sub_le _ _).trans (add_le_add (hone _ _) (hK _ _)))
    simpa only [hcard] using h.trans_eq (by rw [hcard];ring)
  have hQ:mass Q≤8:=by
    have h:=bounded_mass Q 2 (fun a b=>show ‖(1:M Iₑ) a b-(Jₑ*K₀ m h:M Iₑ) a b‖≤2 by
      rw [J_mul];exact (norm_sub_le _ _).trans (by linarith [hone a b,tree_entry m h hm hh (Vu.DefectActualPairedEntryCap.swap a) b]))
    rw [hcard] at h; linarith
  have exactE:K-K₀ m h=P*W*Q:=exact_back D K m h ht hD
  have hA:‖(K-K₀ m h:M Iₑ) i j‖≤(32*(1+B))*mass W:=by
    rw [exactE];apply (entry_le_mass _ _ _).trans
    exact (mass_mul (P*W) Q).trans ((mul_le_mul ((mass_mul P W).trans (mul_le_mul_of_nonneg_right hP (mass_nonneg _))) hQ (mass_nonneg _) (mul_nonneg (by positivity) (mass_nonneg W))).trans_eq (by ring))
  have hs:=pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hw:=mass_square W;rw [hcard] at hw
  rw [mul_pow] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans_eq (by unfold errSum;dsimp only [W];ring))
theorem actual (G:Graph N d) (η B:ℝ) (hd:3≤d) (hη:0<η) (hB:0≤B) (e:OrientedEdge G)
    (hb:∀i j,‖old G (edgeSite e) η i j‖≤B) (i j:Iₑ):
    ‖(old G (edgeSite e) η-K₀ (center d η) (g d η):M Iₑ) i j‖^2≤
      4096*(1+B)^2*errSum (cut G (edgeSite e) η) (g d η):=
  block _ _ _ _ (center_law d η hd hη) (center_norm d η hd hη) (cavity_norm d η hd hη) (cut_equation G (edgeSite e) η hη) B hB hb i j
#print axioms exact_back
#print axioms block
#print axioms actual
end Vu.DefectActualBondReinsertionVariance
