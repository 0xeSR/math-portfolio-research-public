import scripts.DefectActualMicroscopicTransfer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic

/-!
STATUS: source draft, not yet independently elaborated. Do not count as passing.

# Actual common-cap resolvent integration to mesoscopic/micro displacement

The scalar pointwise common-event bounds of the microscopic transfer
must be integrated before removing the good event. No unconditional
logdet or bad-event moment is used. This finite FTC/Fubini/Markov bridge
will discharge the actual hmeso probability input from that precise
stochastic resolvent obligation and a deterministic integrated envelope.
-/
noncomputable section
open Filter Set MeasureTheory intervalIntegral
open scoped BigOperators Classical Topology
namespace Vu.DefectActualMesoscopicDisplacement
open Vu.DefectUniformGraphEndpoint Vu.DefectUniformGraphTransportLedger
  Vu.DefectActualPotentialDeriv Vu.DefectActualSpectralLog
  Vu.DefectActualMicroscopicTransfer

/-- Common-event integral bound under a finite actual probability law:
pointwise truncated first moments, then finite Fubini, then Markov.
There is no estimate imposed on the integrand outside `good`. -/
theorem common_good_integral_probability {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (good : Ω→Prop) (Z : Ω→ℝ→ℝ) (a b δ s : ℝ)
    (hab : a≤b) (hδ : 0<δ) (hs : 0<s)
    (hZ : ∀ w, ContinuousOn (Z w) (Icc a b))
    (envelope : ℝ→ℝ) (henv : IntervalIntegrable envelope volume a b)
    (hbound : ∀ t ∈ Icc a b,
      (∫ w, if good w then |Z w t| else 0 ∂μ)≤envelope t) :
    μ.real {w | δ < |(∫ t in a..b, Z w t)/s|}≤
      μ.real {w | ¬good w}+(∫ t in a..b, envelope t)/(δ*s) := by
  let f : Ω→ℝ→ℝ := fun w t=>if good w then |Z w t| else 0
  let Y : Ω→ℝ := fun w=>∫ t in a..b, f w t
  have hf (w : Ω) : ContinuousOn (f w) (Icc a b) := by
    by_cases hw : good w
    · simpa [f,hw] using (hZ w).abs
    · simpa only [f,if_neg hw] using (continuousOn_const : ContinuousOn (fun _ : ℝ=> (0:ℝ)) (Icc a b))
  have hfI (w : Ω) : IntervalIntegrable (f w) volume a b := (hf w).intervalIntegrable_of_Icc hab
  have hY0 (w : Ω) : 0≤Y w := by
    apply intervalIntegral.integral_nonneg hab
    intro t ht
    by_cases hw : good w <;> simp [f,hw]
  let E : Set Ω := {w | δ*s<Y w}
  have hsub : {w : Ω | δ < |(∫ t in a..b, Z w t)/s|} ⊆
      {w | ¬good w}∪E := by
    intro w hw
    by_cases hg : good w
    · right
      rw [Set.mem_setOf_eq,abs_div,abs_of_pos hs] at hw
      have h := (lt_div_iff₀ hs).1 hw
      have hle := intervalIntegral.abs_integral_le_integral_abs (μ:=volume) (f:=Z w) hab
      have hY : Y w=∫ t in a..b, |Z w t| := by simp [Y,f,hg]
      exact h.trans_le (by rw [hY]; exact hle)
    · exact Or.inl hg
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hmarkov : δ*s*μ.real E≤∫ w, Y w ∂μ := by
    calc
      _ = ∫ w, E.indicator (fun _=>δ*s) w ∂μ := by
        rw [integral_indicator_const _ hE]
        simp [smul_eq_mul,mul_comm]
      _ ≤ _ := by
        apply integral_mono Integrable.of_finite Integrable.of_finite
        intro w
        by_cases h : w∈E
        · rw [Set.indicator_of_mem h]; exact (show δ*s<Y w from h).le
        · rw [Set.indicator_of_not_mem h]; exact hY0 w
  have hFubini : (∫ w, Y w ∂μ)=∫ t in a..b, (∫ w, f w t ∂μ) := by
    rw [integral_fintype _ Integrable.of_finite]
    simp only [smul_eq_mul]
    calc
      _ = ∑ w, ∫ t in a..b, μ.real {w}*f w t := by
        apply Finset.sum_congr rfl
        intro w _
        simp [Y,intervalIntegral.integral_const_mul]
      _ = ∫ t in a..b, ∑ w, μ.real {w}*f w t := by
        symm
        apply intervalIntegral.integral_finset_sum
        intro w _
        exact (hfI w).const_mul _
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro t ht
        change (∑ w,μ.real {w}*f w t)= ∫ w, f w t ∂μ
        rw [integral_fintype _ Integrable.of_finite]
        simp [smul_eq_mul]
  have htI : IntervalIntegrable (fun t=>∫ w, f w t ∂μ) volume a b := by
    have H : ContinuousOn (fun t=>∑ w, μ.real {w}*f w t) (Icc a b) :=
      continuousOn_finset_sum _ (fun w _=>(continuousOn_const.mul (hf w)))
    have heq : (fun t=>∫ w, f w t ∂μ)=(fun t=>∑ w, μ.real {w}*f w t) := by
      funext t
      rw [integral_fintype _ Integrable.of_finite]
      simp [smul_eq_mul]
    rw [heq]
    exact H.intervalIntegrable_of_Icc hab
  have hYenv : (∫ w, Y w ∂μ)≤∫ t in a..b, envelope t := by
    rw [hFubini]
    exact intervalIntegral.integral_mono_on hab htI henv (fun t ht=>hbound t ht)
  have hprob : μ.real E≤(∫ t in a..b,envelope t)/(δ*s) := by
    apply (le_div_iff₀ (mul_pos hδ hs)).2
    simpa [mul_comm] using hmarkov.trans hYenv
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add_left hprob _))

/-- Exact normalized scalar-resolvent derivative on the t=Nη scale. -/
def scalarDeviation {N d : ℕ} (g : RegularGraph N d) (t : ℝ) : ℝ :=
  centeredLogDerivative N d (t/(N:ℝ)) g/(N:ℝ)

theorem scalarDeviation_continuousOn {N d : ℕ} (g : RegularGraph N d)
    (hd : 3≤d) (hN : 0<N) (a b : ℝ) (ha : 0<a) :
    ContinuousOn (scalarDeviation g) (Icc a b) := by
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hη (t : ℝ) (ht : t∈Icc a b) : 0<t/(N:ℝ) := div_pos (ha.trans_le ht.1) hN'
  let z : Fin N→ℝ→ℂ := fun i t=>(actualEigenvalue g i:ℂ)-((t/(N:ℝ):ℝ):ℂ)*Complex.I
  have hz (i : Fin N) : ContinuousOn (fun t=>(z i t)⁻¹) (Icc a b) := by
    apply ContinuousOn.inv₀
    · dsimp [z]; fun_prop
    · intro t ht; exact shifted_eigenvalue_nonzero (actualEigenvalue g i) (t/(N:ℝ)) (hη t ht)
  have hsum : ContinuousOn (fun t=> (∑ i, (z i t)⁻¹ : ℂ).im) (Icc a b) :=
    Complex.continuous_im.comp_continuousOn (continuousOn_finset_sum _ (fun i _=>hz i))
  have hu : ContinuousOn (fun t=>cavityU d (t/(N:ℝ))) (Icc a b) := by
    intro t ht
    exact ((cavityU_deriv d (t/(N:ℝ)) hd (hη t ht).le).continuousAt.comp (f:=fun x : ℝ=>x/(N:ℝ))
      (show ContinuousAt (fun x : ℝ=>x/(N:ℝ)) t by fun_prop)).continuousWithinAt
  have hC : ContinuousOn (fun t=> (cavityU d (t/(N:ℝ)))/(1+(cavityU d (t/(N:ℝ)))^2))
      (Icc a b) := hu.div (continuousOn_const.add (hu.pow 2)) (fun _ _ => by positivity)
  have H := (hsum.sub ((continuousOn_const (c:=(N:ℝ))).mul hC)).div_const (N:ℝ)
  apply H.congr
  intro t ht
  unfold scalarDeviation centeredLogDerivative
  rw [shifted_inverse_spectral_trace _ (shifted_adjacency_hermitian g) _ (hη t ht)]
  rfl

theorem scaled_heightNormalized_deriv {N d : ℕ} (g : RegularGraph N d)
    (hd : 3≤d) (hN : 0<N) (t : ℝ) (ht : 0<t) :
    HasDerivAt (fun x=>heightNormalized N d (x/(N:ℝ)) g)
      (scalarDeviation g t/Real.sqrt (Real.log (N:ℝ))) t := by
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  convert (heightNormalized_deriv N d g (t/(N:ℝ)) hd (div_pos ht hN')).comp t
    ((hasDerivAt_id t).div_const (N:ℝ)) using 1
  unfold scalarDeviation
  ring

theorem meso_micro_exact_integral {N d : ℕ} (g : RegularGraph N d)
    (B : ℕ) (Y : ℝ) (hd : 3≤d) (hN : 0<N) (hY : 0<Y)
    (hab : Y/densityZero d≤(Real.log (N:ℝ))^B) :
    smoothNormalized N d B g-microscopicCenteredNormalized N d Y g=
      (∫ t in Y/densityZero d..(Real.log (N:ℝ))^B, scalarDeviation g t)/
        Real.sqrt (Real.log (N:ℝ)) := by
  let a := Y/densityZero d
  let b := (Real.log (N:ℝ))^B
  have ha : 0<a := div_pos hY (densityZero_pos d hd)
  have hI : IntervalIntegrable (fun t=>scalarDeviation g t/Real.sqrt (Real.log (N:ℝ))) volume a b := (scalarDeviation_continuousOn g hd hN a b ha).div_const
    (Real.sqrt (Real.log (N:ℝ))) |>.intervalIntegrable_of_Icc hab
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t=>heightNormalized N d (t/(N:ℝ)) g)
    (f':=fun t=>scalarDeviation g t/Real.sqrt (Real.log (N:ℝ)))
    (by rw [uIcc_of_le hab]; intro t ht; exact scaled_heightNormalized_deriv g hd hN t (ha.trans_le ht.1)) hI
  rw [intervalIntegral.integral_div] at H
  have hmicro : a/(N:ℝ)=microHeight N d Y := by
    change Y/densityZero d/(N:ℝ)=Y/((N:ℝ)*densityZero d)
    rw [div_div,mul_comm (densityZero d)]
  dsimp only at H
  rw [hmicro] at H
  exact H.symm

/-- Even the simpler common envelope C loglogN/t suffices; the resulting
(loglogN)^2 bound is still negligible compared with sqrt(logN). -/
theorem log_sq_div_sqrt_atTop :
    Tendsto (fun x : ℝ=>(Real.log x)^2/Real.sqrt x) atTop (𝓝 0) := by
  have H : Tendsto (fun x : ℝ=>Real.log x/x^(1/4:ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : 0<(1/4:ℝ))).tendsto_div_nhds_zero
  have H2 := H.pow 2
  simp only [zero_pow (by decide : 2≠0)] at H2
  apply H2.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [div_pow,Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hx.le]
  norm_num

theorem loglog_envelope_integral_limit (N : ℕ→ℕ) (B : ℕ) (a C : ℝ)
    (ha : 0<a) (hN : ∀ n,1<N n) (hNinf : Tendsto N atTop atTop) :
    Tendsto (fun n=>(∫ t in a..(Real.log ((N n):ℝ))^B,
      C*Real.log (Real.log ((N n):ℝ))/t)/Real.sqrt (Real.log ((N n):ℝ))) atTop (𝓝 0) := by
  have hnreal : Tendsto (fun n=>(N n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hNinf
  have hln := Real.tendsto_log_atTop.comp hnreal
  have h1 : Tendsto (fun x : ℝ=>Real.log x/Real.sqrt x) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : 0<(1/2:ℝ))).tendsto_div_nhds_zero
  have H' : Tendsto (fun n=>C*((B:ℝ)*((Real.log (Real.log ((N n):ℝ)))^2/
      Real.sqrt (Real.log ((N n):ℝ)))-Real.log a*(Real.log (Real.log ((N n):ℝ))/
      Real.sqrt (Real.log ((N n):ℝ))))) atTop (𝓝 0) := by
    simpa using (((log_sq_div_sqrt_atTop.comp hln).const_mul (B:ℝ)).sub
      ((h1.comp hln).const_mul (Real.log a))).const_mul C
  apply H'.congr'
  filter_upwards [] with n
  have hN' : (1:ℝ)<N n := by exact_mod_cast hN n
  have hl : 0<Real.log ((N n):ℝ) := Real.log_pos hN'
  have hb := pow_pos hl B
  simp only [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos ha hb,
    Real.log_div hb.ne' ha.ne',Real.log_pow]
  ring

/-- Actual mesoscopic-to-microscopic smoothing in probability, deduced from
pointwise common-event scalar resolvent first moments. This is the precise
unproved stochastic input from the anti-inversion argument, not an assumed
logdet smoothing conclusion. -/
theorem actual_meso_displacement_of_common_resolvent (N : ℕ→ℕ) (d B : ℕ) (Y C : ℝ)
    [∀ n, Nonempty (RegularGraph (N n) d)]
    (hd : 3≤d) (hY : 0<Y) (hN : ∀ n,1<N n) (hNinf : Tendsto N atTop atTop)
    (good : (n : ℕ)→RegularGraph (N n) d→Prop)
    (hbad : Tendsto (fun n=>(regularGraphLaw (N n) d).real {g | ¬good n g}) atTop (𝓝 0))
    (hband : ∀ᶠ n in atTop, Y/densityZero d≤(Real.log ((N n):ℝ))^B)
    (hmoment : ∀ᶠ n in atTop, ∀ t∈Icc (Y/densityZero d) ((Real.log ((N n):ℝ))^B),
      (∫ g, if good n g then |scalarDeviation g t| else 0 ∂(regularGraphLaw (N n) d))≤
        C*Real.log (Real.log ((N n):ℝ))/t) :
    ∀ δ>0, Tendsto (fun n=>(regularGraphLaw (N n) d).real
      {g | δ < |microscopicCenteredNormalized (N n) d Y g-smoothNormalized (N n) d B g|})
      atTop (𝓝 0) := by
  intro δ hδ
  let a := Y/densityZero d
  have ha : 0<a := div_pos hY (densityZero_pos d hd)
  have henv := loglog_envelope_integral_limit N B a C ha hN hNinf
  have hEn : Tendsto (fun n=>(∫ t in a..(Real.log ((N n):ℝ))^B,
      C*Real.log (Real.log ((N n):ℝ))/t)/(δ*Real.sqrt (Real.log ((N n):ℝ)))) atTop (𝓝 0) := by
    simpa [div_div,mul_comm] using henv.div_const δ
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hE := hEn.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity))
  have hB := hbad.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity))
  filter_upwards [hband,hmoment,hE,hB] with n hb hn hεE hεB
  let b := (Real.log ((N n):ℝ))^B
  let s := Real.sqrt (Real.log ((N n):ℝ))
  have hN' : (1:ℝ)<N n := by exact_mod_cast hN n
  have hs : 0<s := Real.sqrt_pos.2 (Real.log_pos hN')
  have heC : ContinuousOn (fun t=>C*Real.log (Real.log ((N n):ℝ))/t) (Icc a b) :=
    continuousOn_const.div continuousOn_id (fun t ht=>(ha.trans_le ht.1).ne')
  have hprob := common_good_integral_probability (regularGraphLaw (N n) d)
    (good n) (fun g t=>scalarDeviation g t) a b δ s hb hδ hs
    (fun g=>scalarDeviation_continuousOn g hd (Nat.zero_lt_one.trans (hN n)) a b ha)
    _ (heC.intervalIntegrable_of_Icc hb) hn
  have heq : {g : RegularGraph (N n) d |
      δ < |microscopicCenteredNormalized (N n) d Y g-smoothNormalized (N n) d B g|}=
      {g | δ < |(∫ t in a..b,scalarDeviation g t)/s|} := by
    ext g
    rw [Set.mem_setOf_eq,Set.mem_setOf_eq,abs_sub_comm,
      meso_micro_exact_integral g B Y hd (Nat.zero_lt_one.trans (hN n)) hY hb]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg,heq]
  exact hprob.trans_lt (by dsimp [a,b,s] at *; linarith)

#print axioms common_good_integral_probability
#print axioms scalarDeviation_continuousOn
#print axioms scaled_heightNormalized_deriv
#print axioms meso_micro_exact_integral
#print axioms log_sq_div_sqrt_atTop
#print axioms loglog_envelope_integral_limit
#print axioms actual_meso_displacement_of_common_resolvent

end Vu.DefectActualMesoscopicDisplacement
