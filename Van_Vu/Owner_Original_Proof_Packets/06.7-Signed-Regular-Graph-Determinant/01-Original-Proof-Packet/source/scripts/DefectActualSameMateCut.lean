import scripts.DefectActualFixedRemoteRows
import scripts.DefectActualRemoteRemainderMoment
import scripts.DefectActualSameEdgePuncture
/-! Removing a root set before or after cutting the actual *own* edge:
a uniform bound on the one-edge resolvent transform in two different
ambient spaces, with a squared Frobenius error in the old physical
blocks. No separate assumption on either deleted resolvent. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualVariableBlockJet Vu.DefectActualRemoteJetEnergy Vu.DefectActualFixedRemoteRows
  Vu.DefectActualRegularSwitchLaw Vu.DefectUniformGraphEndpoint Vu.DefectOrientedCovariance
  Vu.DefectActualSameEdgePuncture Vu.DefectActualSpectralLog Vu.DefectActualRemoteRemainderMoment
namespace Vu.DefectActualSameMateCut
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
local notation "J₀" => Vu.DefectActualPairedEntryCap.J
variable {V W:Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
theorem cut (H:M V) (hH:H.IsHermitian) (H':M W) (hH':H'.IsHermitian) (z:ℂ) (hz:0<z.im)
    (f:I 1→V) (f':I 1→W) (m h:ℂ) (ε:ℝ) (hh:‖h‖≤1) (ht:h*(1+m*h)=m)
    (hε:0≤ε) (hs:ε≤1/16) (he:∀a b,‖green H z (f a) (f b)-K₀ m h a b‖≤ε)
    (he':∀a b,‖green H' z (f' a) (f' b)-K₀ m h a b‖≤ε) (i j:I 1):
    ‖green (H-edges f) z (f i) (f j)-green (H'-edges f') z (f' i) (f' j)‖^2≤
      82944*∑a,∑b,‖green H z (f a) (f b)-green H' z (f' a) (f' b)‖^2:=by
  let K:=box f (green H z);let K':=box f' (green H' z)
  let D:=box f (green (H-edges f) z);let D':=box f' (green (H'-edges f') z)
  have hc:(Fintype.card (I 1):ℝ)=2:=by norm_num [I,Fintype.card_prod]
  have hs':8*(Fintype.card (I 1):ℝ)*ε≤1:=by rw [hc];linarith
  have hD:=actual_equation H hH z hz f;have hD':=actual_equation H' hH' z hz f'
  have ha:=cap_of_stability D K m h ε hh ht hε hs' hD (by simpa only [K,box_entry] using he)
  have ha':=cap_of_stability D' K' m h ε hh ht hε hs' hD' (by simpa only [K',box_entry] using he')
  have hl:mass (L D' J₀)≤12:=by simpa only [hc] using (mass_bounds D' ha').1.trans_eq (by rw [hc];norm_num)
  have hr:mass (R D J₀)≤12:=by simpa only [hc] using (mass_bounds D ha).2.trans_eq (by rw [hc];norm_num)
  have hv:=difference D K D' K' J₀ hD hD'
  have heq:‖(D-D') i j‖≤144*mass (K-K'):=by
    rw [hv]
    refine (triple_entry _ _ _ _ _).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hl (mass_nonneg _)) hr (mass_nonneg _)
      (mul_nonneg (by norm_num) (mass_nonneg _))).trans_eq (by ring)
  have hsq:=pow_le_pow_left₀ (norm_nonneg _) heq 2
  rw [mul_pow] at hsq
  have hh':=mul_le_mul_of_nonneg_left (mass_square (K-K')) (sq_nonneg (144:ℝ))
  rw [hc] at hh'
  calc
    _ = ‖(D-D') i j‖^2:=by simp only [D,D',Matrix.sub_apply,box_entry]
    _ ≤ _ := hsq
    _ ≤ _ := hh'
    _ = _ := by simp only [K,K',Matrix.sub_apply,box_entry];ring
#print axioms cut
end Vu.DefectActualSameMateCut
