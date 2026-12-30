import SpielmanC13AngularBandRecovery
import SpielmanBiconicFeasibility
import Mathlib.MeasureTheory.Function.L2Space
namespace C13Repair
open MeasureTheory Set SmoothedGaussian BiconicSmoothed
open scoped RealInnerProductSpace ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1600000
variable {n:ℕ}

def normalize (x:V n):V n:=‖x‖⁻¹•x
lemma normalize_measurable : Measurable (normalize (n:=n)) := by unfold normalize; fun_prop
lemma normalize_norm_le (x:V n):‖normalize x‖≤1:=by
  by_cases hx:x=0
  · simp [normalize,hx]
  · exact (norm_smul_inv_norm (𝕜:=ℝ) hx).le

def angle (C:ProperCone ℝ (V n)):ℝ:=(isotropic 1).real (C:Set (V n))
def coneMean (C:ProperCone ℝ (V n)):V n:=∫ x in (C:Set (V n)),normalize x ∂isotropic 1

lemma angle_le_one (C:ProperCone ℝ (V n)):angle C≤1:=by
  unfold angle
  simpa using (measureReal_mono (μ:=isotropic 1) (subset_univ (C:Set (V n))))

lemma mean_norm (C:ProperCone ℝ (V n)):‖coneMean C‖≤angle C:=by
  have h:=norm_integral_le_of_norm_le_const (μ:=(isotropic 1).restrict (C:Set (V n))) (f:=normalize) (C:=1) (Filter.Eventually.of_forall normalize_norm_le)
  rw [one_mul,measureReal_restrict_apply_univ] at h
  exact h

lemma mean_lower_unit (C:ProperCone ℝ (V n)) (hΘ:0<angle C)
    (y:V n) (hy:y∈ProperCone.innerDual (C:Set (V n))) (hyN:‖y‖=1):
    angle C^2/(16*((n:ℝ)+1))≤⟪coneMean C,y⟫:=by
  let μ:=isotropic (ι:=Fin n) 1
  let Θ:=angle C
  let r:=Θ/(8*((n:ℝ)+1))
  let B:Set (V n):={x|0≤normalCoord y x ∧ normalCoord y x≤r*‖x‖}
  let G:Set (V n):=(C:Set (V n))\B
  have hΘ1:Θ≤1:=angle_le_one C
  have hr:0<r:=by dsimp [r];positivity
  have hr1:r≤1/2:=by dsimp [r]; apply (div_le_iff₀ (by positivity)).2; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hB:MeasurableSet B:=(measurableSet_le measurable_const (normal_measurable y)).inter (measurableSet_le (normal_measurable y) (by fun_prop))
  have hG:MeasurableSet G:=C.isClosed.measurableSet.diff hB
  have hband:=angular_band y hyN r hr.le hr1
  have hBr : μ.real B≤Θ/2:=by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hband
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    change μ.real B≤4*r*((n:ℝ)+1) at hh
    have he:4*r*((n:ℝ)+1)=Θ/2:=by dsimp [r];field_simp;ring
    linarith
  have hGmass : Θ/2≤μ.real G:=by
    have he:=measureReal_diff_add_inter (μ:=μ) (s:=(C:Set (V n))) hB
    have hs: μ.real ((C:Set (V n))∩B)≤μ.real B:=measureReal_mono inter_subset_right
    change μ.real G+μ.real ((C:Set (V n))∩B)=Θ at he
    linarith
  let μC:=μ.restrict (C:Set (V n))
  have hμG : μC.real G=μ.real G:=by
    unfold μC
    rw [measureReal_restrict_apply hG,inter_eq_left.mpr diff_subset]
  have hfn : Integrable (normalize (n:=n)) μC:=
    (integrable_const (1:ℝ)).mono' normalize_measurable.aestronglyMeasurable (Filter.Eventually.of_forall normalize_norm_le)
  have hinner : Integrable (fun x:V n=>⟪y,normalize x⟫) μC:=hfn.const_inner y
  have hI : Integrable (G.indicator fun _=>r) μC:=(integrable_const r).indicator hG
  have hmono : ∀ᵐ x ∂μC,G.indicator (fun _=>r) x≤⟪y,normalize x⟫:=by
    filter_upwards [ae_restrict_mem C.isClosed.measurableSet] with x hx
    have hx0 : 0≤normalCoord y x := by
      unfold normalCoord
      exact (ProperCone.mem_innerDual.mp hy) hx
    have hnx : 0≤⟪y,normalize x⟫:=by
      unfold normalize
      rw [real_inner_smul_right,real_inner_comm x y]
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hx0
    by_cases hg:x∈G
    · rw [indicator_of_mem hg]
      have hb' : x∉B:=hg.2
      have hx' : r*‖x‖<normalCoord y x:=lt_of_not_ge fun h=>hb' ⟨hx0,h⟩
      have hxn:0<‖x‖:=by
        by_contra! hn
        have hxzero:=norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
        simp [hxzero,normalCoord] at hx'
      unfold normalize
      rw [real_inner_smul_right,real_inner_comm x y]
      apply le_of_lt
      rw [inv_mul_eq_div]
      exact (lt_div_iff₀ hxn).2 hx'
    · rw [indicator_of_notMem hg]; exact hnx
  have hmono' := integral_mono_ae hI hinner hmono
  rw [integral_indicator hG,integral_const,smul_eq_mul,measureReal_restrict_apply_univ,hμG,integral_inner hfn] at hmono'
  have hprod:=mul_le_mul_of_nonneg_left hGmass hr.le
  have heq:Θ^2/(16*((n:ℝ)+1))=r*(Θ/2):=by dsimp [r]; field_simp [show (n:ℝ)+1≠0 by positivity]; ring
  change Θ^2/(16*((n:ℝ)+1))≤⟪coneMean C,y⟫
  rw [heq,real_inner_comm]
  exact hprod.trans (by convert hmono' using 1 <;> ring)

/-- Positive ambient Gaussian solid angle guarantees a unit direction
with dual margin linear in that angle and inverse-linear in dimension.
No sphere polar decomposition or hidden geometric constant. -/
theorem unit_margin_of_angle (hn:0<n) (C:ProperCone ℝ (V n)) (hΘ:0<angle C):
    ∃ u:V n,‖u‖=1 ∧ ∀ y∈ProperCone.innerDual (C:Set (V n)),
      (angle C/(16*((n:ℝ)+1)))*‖y‖≤⟪u,y⟫:=by
  let Θ:=angle C
  let w:=coneMean C
  by_cases h : ∃ y∈ProperCone.innerDual (C:Set (V n)),y≠0
  · obtain ⟨y,hy,hy0⟩:=h
    let t:V n:=‖y‖⁻¹•y
    have ht : t∈ProperCone.innerDual (C:Set (V n)):=
      (ProperCone.innerDual (C:Set (V n))).smul_mem hy (inv_nonneg.mpr (norm_nonneg _))
    have htn : ‖t‖=1:=norm_smul_inv_norm (𝕜:=ℝ) hy0
    have hlow:=mean_lower_unit C hΘ t ht htn
    have hw0 : w≠0:=by intro hw; change Θ^2/(16*((n:ℝ)+1))≤⟪w,t⟫ at hlow; rw [hw,inner_zero_left] at hlow; exact (not_le_of_gt (by positivity : 0<Θ^2/(16*((n:ℝ)+1)))) hlow
    have hwpos:=norm_pos_iff.mpr hw0
    let u:V n:=‖w‖⁻¹•w
    refine ⟨u,norm_smul_inv_norm (𝕜:=ℝ) hw0,?_⟩
    intro z hz
    by_cases hz0:z=0
    · simp [hz0]
    let v:V n:=‖z‖⁻¹•z
    have hv : v∈ProperCone.innerDual (C:Set (V n)):=(ProperCone.innerDual (C:Set (V n))).smul_mem hz (inv_nonneg.mpr (norm_nonneg _))
    have hvn : ‖v‖=1:=norm_smul_inv_norm (𝕜:=ℝ) hz0
    have hzpos:=norm_pos_iff.mpr hz0
    have hlow:=mean_lower_unit C hΘ v hv hvn
    change Θ^2/(16*((n:ℝ)+1))≤⟪w,v⟫ at hlow
    have hwn : ‖w‖≤Θ:=mean_norm C
    have hbase : Θ/(16*((n:ℝ)+1))≤⟪u,v⟫:=by
      unfold u
      rw [real_inner_smul_left,inv_mul_eq_div]
      apply (le_div_iff₀ hwpos).mpr
      have hh:=mul_le_mul_of_nonneg_left hwn (show 0≤Θ/(16*((n:ℝ)+1)) by positivity)
      exact hh.trans (by convert hlow using 1 <;> ring)
    have heq : ‖z‖•v=z:=by dsimp [v];rw [smul_smul,mul_inv_cancel₀ hzpos.ne',one_smul]
    have hm:=mul_le_mul_of_nonneg_left hbase hzpos.le
    rw [←real_inner_smul_right,heq] at hm
    simpa only [mul_comm] using hm
  · push_neg at h
    let u:V n:=EuclideanSpace.single ⟨0,hn⟩ 1
    exact ⟨u,by simp [u],fun y hy=>by rw [h y hy]; simp⟩

#print axioms mean_lower_unit
#print axioms unit_margin_of_angle
end
end C13Repair
