import scripts.DefectTransportCoefficient
import scripts.DefectActualSpectralLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
Kernel replay: Lean 4.19, clean exit 0; all printed declarations use only standard axioms.

# Exact McKay potential derivative and normalized microscopic center bias

Discharges the deterministic centering difference in the real/micro
smoothing transfer, independently of any graph probability estimate.
-/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators Classical
namespace Vu.DefectActualPotentialDeriv
open Vu.DefectUniformGraphEndpoint Vu.DefectTransportCoefficient

theorem cavityU_deriv (d : ℕ) (η : ℝ) (hd : 3≤d) (hη : 0≤η) :
    HasDerivAt (cavityU d)
      (-cavityU d η/Real.sqrt (η^2+4*((d:ℝ)-1))) η := by
  have hd' : (3:ℝ)≤d := by exact_mod_cast hd
  let q : ℝ := (d:ℝ)-1
  have hq : 0<q := by dsimp [q]; linarith
  let s := Real.sqrt (η^2+4*q)
  have hs : 0<s := Real.sqrt_pos.2 (by positivity)
  have hden : 0<η+s := add_pos_of_nonneg_of_pos hη hs
  have harg : HasDerivAt (fun x : ℝ => x^2+4*q) (2*η) η := by
    convert (hasDerivAt_pow 2 η).add_const (4*q) using 1; ring
  have hsD : HasDerivAt (fun x : ℝ => Real.sqrt (x^2+4*q)) (η/s) η := by
    convert harg.sqrt (by positivity : η^2+4*q≠0) using 1
    change η/s = 2*η/(2*s)
    field_simp [ne_of_gt hs]; ring
  have hD := (hasDerivAt_id η).add hsD
  have H := (hasDerivAt_const η (2:ℝ)).div hD (ne_of_gt hden)
  convert H using 1
  change -(2/(η+s))/s = (0*(η+s)-2*(1+η/s))/(η+s)^2
  field_simp [ne_of_gt hs,ne_of_gt hden]; ring

theorem cavityU_sqrt_relation (d : ℕ) (η : ℝ) (hd : 3≤d) (hη : 0≤η) :
    Real.sqrt (η^2+4*((d:ℝ)-1))*cavityU d η=
      1+((d:ℝ)-1)*(cavityU d η)^2 := by
  have hd' : (3:ℝ)≤d := by exact_mod_cast hd
  let q : ℝ := (d:ℝ)-1
  have hq : 0<q := by dsimp [q]; linarith
  let s := Real.sqrt (η^2+4*q)
  have hs : 0<s := Real.sqrt_pos.2 (by positivity)
  have hss : s^2=η^2+4*q := Real.sq_sqrt (by positivity)
  have hden : 0<η+s := add_pos_of_nonneg_of_pos hη hs
  change s*(2/(η+s))=1+q*(2/(η+s))^2
  field_simp [ne_of_gt hden]
  nlinarith [hss]

theorem mckayPotential_deriv (d : ℕ) (η : ℝ) (hd : 3≤d) (hη : 0≤η) :
    HasDerivAt (mckayPotential d) (cavityU d η/(1+(cavityU d η)^2)) η := by
  let u := cavityU d η
  let s := Real.sqrt (η^2+4*((d:ℝ)-1))
  have hd' : (3:ℝ)≤d := by exact_mod_cast hd
  have hq : 0<(d:ℝ)-1 := by linarith
  have hu : 0<u := cavityU_pos d η hd hη
  have hs : 0<s := Real.sqrt_pos.2 (by positivity)
  have huD : HasDerivAt (cavityU d) (-u/s) η := cavityU_deriv d η hd hη
  have hlogU := huD.log (ne_of_gt hu)
  have huSq := (huD.pow 2).const_add 1
  have hlog1 := huSq.log (by positivity : 1+(cavityU d η)^2≠0)
  have H := hlogU.neg.sub (hlog1.const_mul (((d:ℝ)-2)/2))
  convert H using 1
  norm_num only [Nat.reduceSub,pow_one]
  change u/(1+u^2)= -((-u/s)/u)-((d:ℝ)-2)/2*(2*u*(-u/s)/(1+u^2))
  have hrel : s*u=1+((d:ℝ)-1)*u^2 := cavityU_sqrt_relation d η hd hη
  have h1 : -(-u/s/u)=1/s := by field_simp [ne_of_gt hu,ne_of_gt hs]; ring
  have hden : 1+u^2≠0 := by positivity
  have h2 : ((d:ℝ)-2)/2*(2*u*(-u/s)/(1+u^2))=
      -(((d:ℝ)-2)*u^2)/(s*(1+u^2)) := by
    field_simp [ne_of_gt hs,hden]; ring
  rw [h1,h2]
  calc
    u/(1+u^2) = (s*u)/(s*(1+u^2)) := by field_simp [ne_of_gt hs,hden]; ring
    _ = (1+((d:ℝ)-1)*u^2)/(s*(1+u^2)) := by rw [hrel]
    _ = _ := by field_simp [ne_of_gt hs,hden]; ring

theorem mckay_derivative_bound (d : ℕ) (η : ℝ) (hd : 3≤d) (hη : 0≤η) :
    ‖cavityU d η/(1+(cavityU d η)^2)‖≤1/2 := by
  have hu := cavityU_pos d η hd hη
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by positivity : 0<1+(cavityU d η)^2)).2
  nlinarith [sq_nonneg (cavityU d η-1)]

theorem mckayPotential_diff_bound (d : ℕ) (η : ℝ) (hd : 3≤d) (hη : 0≤η) :
    |mckayPotential d η-center d|≤η/2 := by
  rw [←mckayPotential_zero d hd]
  have H := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := mckayPotential d) (a:=0) (b:=η) (C:=1/2)
    (f' := fun x => cavityU d x/(1+(cavityU d x)^2))
    (fun x hx => (mckayPotential_deriv d x hd hx.1).hasDerivWithinAt)
    (fun x hx => mckay_derivative_bound d x hd hx.1)
    η ⟨hη,le_rfl⟩
  simpa [Real.norm_eq_abs,div_eq_mul_inv,mul_comm] using H

theorem normalized_potential_bias (N : ℕ→ℕ) (d : ℕ) (Y σ : ℝ)
    (hd : 3≤d) (hY : 0<Y) (hσ : 0<σ) (hN : ∀ n, 0<N n)
    (hNinf : Tendsto N atTop atTop) :
    Tendsto (fun n => ((N n):ℝ)*
      (mckayPotential d (Y/((N n:ℝ)*σ))-center d)/
        Real.sqrt (Real.log ((N n):ℝ))) atTop (𝓝 0) := by
  have hnreal : Tendsto (fun n => (N n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hNinf
  have hs : Tendsto (fun n => Real.sqrt (Real.log ((N n):ℝ))) atTop atTop := by
    simpa [Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (show 0<(1/2:ℝ) by norm_num)).comp
        (Real.tendsto_log_atTop.comp hnreal)
  apply Metric.tendsto_nhds.2
  intro ε hε
  have ht : ∀ᶠ n in atTop, max 1 (Y/(2*σ*ε))<Real.sqrt (Real.log ((N n):ℝ)) :=
    hs.eventually (eventually_gt_atTop _)
  filter_upwards [ht] with n hn
  have hn' : 0<(N n:ℝ) := by exact_mod_cast hN n
  have hspos : 0<Real.sqrt (Real.log ((N n):ℝ)) :=
    lt_trans zero_lt_one ((le_max_left _ _).trans_lt hn)
  have hη : 0≤Y/((N n:ℝ)*σ) := by positivity
  have H := mckayPotential_diff_bound d (Y/((N n:ℝ)*σ)) hd hη
  rw [Real.dist_eq,sub_zero,abs_div,abs_mul,abs_of_pos hn',abs_of_pos hspos]
  apply (div_lt_iff₀ hspos).2
  calc
    _ ≤ (N n:ℝ)*(Y/((N n:ℝ)*σ)/2) := mul_le_mul_of_nonneg_left H hn'.le
    _ = Y/(2*σ) := by field_simp [ne_of_gt hn',ne_of_gt hσ] ; ring
    _ < _ := by
      have H' := (div_lt_iff₀ (by positivity : 0<2*σ*ε)).1
        ((le_max_right _ _).trans_lt hn)
      apply (div_lt_iff₀ (by positivity : 0<2*σ)).2
      nlinarith

/-- Actual centered full spectral-log derivative in the graph model. -/
def centeredLogDerivative (N d : ℕ) (eta : ℝ) (g : RegularGraph N d) : ℝ :=
  (Matrix.trace ((g.val.adjMatrix ℂ-((eta:ℂ)*Complex.I) •
    (1:Matrix (Fin N) (Fin N) ℂ))⁻¹)).im -
    (N:ℝ)*(cavityU d eta/(1+(cavityU d eta)^2))

theorem heightNormalized_deriv (N d : ℕ) (g : RegularGraph N d) (eta : ℝ)
    (hd : 3≤d) (heta : 0<eta) :
    HasDerivAt (fun t => Vu.DefectUniformGraphTransportLedger.heightNormalized N d t g)
      (centeredLogDerivative N d eta g/Real.sqrt (Real.log (N:ℝ))) eta := by
  exact ((Vu.DefectActualSpectralLog.actual_smoothedLogDet_deriv g eta heta).sub
    ((mckayPotential_deriv d eta hd heta.le).const_mul (N:ℝ))).div_const _

def graphWeight (N d : ℕ) (g : RegularGraph N d) : ℂ :=
  ((regularGraphLaw N d).real {g}:ℂ)

theorem phase_eq_complex_exp (u x : ℝ) :
    Vu.DefectLevyBridge.phase u x=Complex.exp ((u:ℂ)*Complex.I*(x:ℂ)) := by
  unfold Vu.DefectLevyBridge.phase
  congr 1
  push_cast
  ring

theorem charAtHeight_eq_sum (N d : ℕ) [Nonempty (RegularGraph N d)] (u eta : ℝ) :
    Vu.DefectUniformGraphTransportLedger.charAtHeight N d u eta =
      ∑ g : RegularGraph N d, graphWeight N d g*Vu.DefectLevyBridge.phase u
        (Vu.DefectUniformGraphTransportLedger.heightNormalized N d eta g) := by
  rw [Vu.DefectUniformGraphTransportLedger.charAtHeight,char_graphLawMap,
    integral_fintype _ Integrable.of_finite]
  simp [graphWeight,Complex.real_smul]

/-- Actual graph characteristic differentiation: finite uniform law,
full smoothed determinant, actual centered trace derivative. This is
the derivative side of the weighted transport equation, independently
of any claimed stochastic switch-moment estimate. -/
theorem actual_charAtHeight_deriv (N d : ℕ) [Nonempty (RegularGraph N d)]
    (u eta : ℝ) (hd : 3≤d) (heta : 0<eta) :
    HasDerivAt (Vu.DefectUniformGraphTransportLedger.charAtHeight N d u)
      ((u:ℂ)*Complex.I/(Real.sqrt (Real.log (N:ℝ)):ℂ) *
        ∑ g : RegularGraph N d, graphWeight N d g*(centeredLogDerivative N d eta g:ℂ)*
          Vu.DefectLevyBridge.phase u
            (Vu.DefectUniformGraphTransportLedger.heightNormalized N d eta g)) eta := by
  have hh := Vu.DefectSpectralLogDeriv.finite_phase_deriv
    (Finset.univ : Finset (RegularGraph N d)) (graphWeight N d)
    (fun g t => Vu.DefectUniformGraphTransportLedger.heightNormalized N d t g)
    (fun g => centeredLogDerivative N d eta g/Real.sqrt (Real.log (N:ℝ)))
    eta ((u:ℂ)*Complex.I) (fun g _ => heightNormalized_deriv N d g eta hd heta)
  convert hh using 1
  · funext t
    simp only [charAtHeight_eq_sum,phase_eq_complex_exp]
  · simp only [phase_eq_complex_exp,Complex.ofReal_div]
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    ring

#print axioms heightNormalized_deriv
#print axioms actual_charAtHeight_deriv

#print axioms cavityU_deriv
#print axioms mckayPotential_deriv
#print axioms mckayPotential_diff_bound
#print axioms normalized_potential_bias

end Vu.DefectActualPotentialDeriv
