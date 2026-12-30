import SpielmanQRRecoveryPrefix
import SpielmanQRRecoveryGaussianBox
import SpielmanQRRecoveryHarmonic
open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal
namespace QRRecovery
open SmoothedGaussian
noncomputable section

theorem box_conditions (N:ℕ) (g:Space) (hg:g∈box N) :
    let A := rawMat (traceIso g)
    1≤A.c ∧ det A≤ -(1/2) ∧ frobSq A≤4 ∧ |tr A|≤1/(16*(N+1:ℝ)) := by
  change |g 0|≤1/(32*(N+1:ℝ)) ∧ |g 3|≤1/32 ∧ g 1 ∈ Set.Icc 1 (5/4) ∧ g 2∈ Set.Icc 1 (5/4) at hg
  obtain ⟨h0,h3,h1,h2⟩ := hg
  have h0' : |g 0|≤1/32 := h0.trans (by
    apply (div_le_iff₀ (by positivity)).2; nlinarith [Nat.cast_nonneg (α:=ℝ) N])
  have hs : 1≤Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  have hs' : 0<Real.sqrt 2 := by positivity
  have ha : |(g 0+g 3)/Real.sqrt 2|≤1/16 := by
    rw [abs_div,abs_of_pos hs']; apply (div_le_iff₀ hs').2
    linarith [abs_add_le (g 0) (g 3)]
  have hd : |(g 0-g 3)/Real.sqrt 2|≤1/16 := by
    rw [abs_div,abs_of_pos hs']; apply (div_le_iff₀ hs').2
    have hsub : |g 0-g 3|≤|g 0|+|g 3| := by simpa [abs_sub_comm] using abs_sub_le (g 0) 0 (g 3)
    linarith [hsub]
  have hab : ((g 0+g 3)/Real.sqrt 2)*((g 0-g 3)/Real.sqrt 2)≤1/256 := by
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      calc
        _ ≤ (1/16:ℝ)*(1/16) := mul_le_mul ha hd (abs_nonneg _) (by norm_num)
        _ = _ := by norm_num)
  have hab2 : ((g 0+g 3)/Real.sqrt 2)^2≤1/256 := by rw [←sq_abs]; nlinarith [abs_nonneg ((g 0+g 3)/Real.sqrt 2)]
  have hd2 : ((g 0-g 3)/Real.sqrt 2)^2≤1/256 := by rw [←sq_abs]; nlinarith [abs_nonneg ((g 0-g 3)/Real.sqrt 2)]
  have hbc : 1≤g 1*g 2 := by
    simpa using mul_le_mul h1.1 h2.1 (show (0:ℝ)≤1 by norm_num) (show 0≤g 1 by linarith [h1.1])
  have hb2 : (g 1)^2≤25/16 := by nlinarith [h1.1,h1.2,mul_nonneg (show 0≤5/4-g 1 by linarith [h1.2]) (show 0≤5/4+g 1 by linarith [h1.1])]
  have hc2 : (g 2)^2≤25/16 := by nlinarith [h2.1,h2.2,mul_nonneg (show 0≤5/4-g 2 by linarith [h2.2]) (show 0≤5/4+g 2 by linarith [h2.1])]
  change 1≤g 2 ∧
    ((g 0+g 3)/Real.sqrt 2)*((g 0-g 3)/Real.sqrt 2)-g 1*g 2≤ -(1/2) ∧
    ((g 0+g 3)/Real.sqrt 2)^2+(g 1)^2+(g 2)^2+((g 0-g 3)/Real.sqrt 2)^2≤4 ∧
    |(g 0+g 3)/Real.sqrt 2+(g 0-g 3)/Real.sqrt 2|≤1/(16*(N+1:ℝ))
  refine ⟨h2.1,by linarith,by linarith,?_⟩
  rw [show (g 0+g 3)/Real.sqrt 2+(g 0-g 3)/Real.sqrt 2=2*g 0/Real.sqrt 2 by ring,
    abs_div,abs_of_pos hs',abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_iff₀ hs').2
  have hmul : 2*(1/(32*(N+1:ℝ)))=1/(16*(N+1:ℝ)) := by field_simp; ring
  rw [←hmul]
  exact (mul_le_mul_of_nonneg_left h0 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) hs)

theorem box_implies_prefix (N:ℕ) : box N ⊆ traceIso ⁻¹' survives N := by
  intro g hg
  obtain ⟨hc,hd,hf,ht⟩ := box_conditions N g hg
  exact ⟨by linarith,by linarith,slow_orbit _ hc hd hf N ht⟩

theorem central_prefix_lower (v:ℝ≥0) (hv:v≠0) (N:ℕ) :
    ENNReal.ofReal ((densityLower v)^4/(4096*(N+1:ℝ))) ≤ isotropic v (survives N) := by
  calc
    _ ≤ isotropic v (box N) := centered_box_lower v hv N
    _ ≤ isotropic v (traceIso ⁻¹' survives N) := measure_mono (box_implies_prefix N)
    _ = _ := by
      rw [←Measure.map_apply traceIso.continuous.measurable (prefix_measurable N),isotropic_map_isometry]

theorem box_bounded (N:ℕ) (g:Space) (hg:g∈box N) : ‖g‖≤2 := by
  change |g 0|≤1/(32*(N+1:ℝ)) ∧ |g 3|≤1/32 ∧ g 1∈ Set.Icc 1 (5/4) ∧ g 2∈ Set.Icc 1 (5/4) at hg
  obtain ⟨h0,h3,h1,h2⟩ := hg
  have h0' : |g 0|≤1/32 := h0.trans (by
    apply (div_le_iff₀ (by positivity)).2; nlinarith [Nat.cast_nonneg (α:=ℝ) N])
  have h0sq := (sq_le_sq₀ (abs_nonneg (g 0)) (by norm_num : (0:ℝ)≤1/32)).2 h0'
  have h3sq := (sq_le_sq₀ (abs_nonneg (g 3)) (by norm_num : (0:ℝ)≤1/32)).2 h3
  rw [sq_abs] at h0sq h3sq
  have h1sq := (sq_le_sq₀ (by linarith [h1.1] : 0≤g 1) (by norm_num : (0:ℝ)≤5/4)).2 h1.2
  have h2sq := (sq_le_sq₀ (by linarith [h2.1] : 0≤g 2) (by norm_num : (0:ℝ)≤5/4)).2 h2.2
  have hs:=EuclideanSpace.real_norm_sq_eq g
  rw [Fin.sum_univ_four] at hs
  nlinarith [norm_nonneg g]

def thin (N:ℕ) : Set Space := traceIso.symm ⁻¹' box N

theorem thin_measurable (N:ℕ) : MeasurableSet (thin N) :=
  (box_measurable N).preimage traceIso.symm.continuous.measurable

theorem thin_subset (N:ℕ) : thin N ⊆ survives N := by
  intro g hg
  have h := box_implies_prefix N hg
  change traceIso (traceIso.symm g)∈survives N at h
  simpa using h

theorem thin_bound (N:ℕ) (g:Space) (hg:g∈thin N) : ‖g‖≤2 := by
  rw [←traceIso.symm.norm_map g]; exact box_bounded N _ hg

theorem thin_mass (v:ℝ≥0) (N:ℕ) : isotropic v (thin N)=isotropic v (box N) := by
  unfold thin
  rw [←Measure.map_apply traceIso.symm.continuous.measurable (box_measurable N),isotropic_map_isometry]

def shiftedPrefix (a:Space) (N:ℕ) : Set Space := {g|g+a∈survives N}

theorem shifted_measurable (a:Space) (N:ℕ) : MeasurableSet (shiftedPrefix a N) :=
  (prefix_measurable N).preimage (measurable_id.add measurable_const)

def tailConstant (v:ℝ≥0) (a:Space) : ℝ := Real.exp (-(‖a‖*2+‖a‖^2/2)/(v:ℝ))*(densityLower v)^4/4096

theorem tailConstant_pos (v:ℝ≥0) (hv:v≠0) (a:Space) : 0<tailConstant v a := by
  have h:=gaussianPDFReal_pos 0 v 2 hv
  unfold tailConstant densityLower; positivity

theorem shifted_prefix_lower (v:ℝ≥0) (hv:v≠0) (a:Space) (N:ℕ) :
    ENNReal.ofReal (tailConstant v a / (N+1:ℝ))≤ isotropic v (shiftedPrefix a N) := by
  have hDensity := gaussianPDFReal_pos 0 v 2 hv
  have h := FeasibilitySmoothed.translate_bounded_lower v hv (thin N) (thin_measurable N)
    (-a) 2 ‖a‖ (by norm_num) (by simp) (thin_bound N)
  rw [thin_mass] at h
  calc
    _ = ENNReal.ofReal (Real.exp (-(‖a‖*2+‖a‖^2/2)/(v:ℝ))) *
          ENNReal.ofReal ((densityLower v)^4/(4096*(N+1:ℝ))) := by
      rw [←ENNReal.ofReal_mul (by positivity)]
      apply congrArg ENNReal.ofReal
      unfold tailConstant; field_simp
    _ ≤ _ := mul_le_mul_left' (centered_box_lower v hv N) _
    _ ≤ isotropic v {g:Space|g-(-a)∈thin N} := h
    _ ≤ _ := by
      apply measure_mono
      intro g hg
      change g+a∈survives N
      exact thin_subset N (show g+a∈thin N by simpa using hg)

def time (A:Space) : ℝ≥0∞ := ∑' n:ℕ,(survives n).indicator (fun _ :Space=>(1:ℝ≥0∞)) A

theorem actual_gaussian_time_infinite (v:ℝ≥0) (hv:v≠0) (a:Space) :
    (∫⁻ g:Space,time (g+a) ∂isotropic v)=⊤ := by
  let K : ℝ≥0 := ⟨tailConstant v a,(tailConstant_pos v hv a).le⟩
  have hK : K≠0 := by
    intro h; have hh:=congrArg (fun x:ℝ≥0=>(x:ℝ)) h; change tailConstant v a=0 at hh
    exact (tailConstant_pos v hv a).ne' hh
  have h := harmonic_events_infinite (isotropic v) (shiftedPrefix a) (shifted_measurable a) K hK
    (fun N=>by
      change (K:ℝ≥0∞)/(N+1)≤ isotropic v (shiftedPrefix a N)
      have he : (K:ℝ≥0∞)/(N+1)=ENNReal.ofReal (tailConstant v a/(N+1:ℝ)) := by
        rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_eq_coe_nnreal (tailConstant_pos v hv a).le]
        simp only [K]
        rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num),ENNReal.ofReal_natCast,ENNReal.ofReal_one]
      rw [he]; exact shifted_prefix_lower v hv a N)
  convert h using 1

#print axioms actual_gaussian_time_infinite
#print axioms central_prefix_lower
end
end QRRecovery
