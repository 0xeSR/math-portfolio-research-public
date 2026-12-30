import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Deterministic endpoint limit for determinant characteristic transport

The preceding stochastic drift, coarse endpoint and smoothing estimates
are distinct hypotheses.  This file checks the final deterministic Gaussian
factor and exact length of the logarithmic mesoscopic band.
-/

open Filter Topology
namespace Vu.DefectTransportLimit

theorem backward_characteristic_limit {ι : Type*} {l : Filter ι}
    (F G : ι → ℂ) (A err : ι → ℝ) (a : ℝ)
    (hA : Tendsto A l (𝓝 a)) (hG : Tendsto G l (𝓝 1))
    (he : Tendsto err l (𝓝 0))
    (hbound : ∀ i, ‖F i - (Real.exp (-A i) : ℂ)*G i‖ ≤ err i) :
    Tendsto F l (𝓝 (Real.exp (-a) : ℂ)) := by
  have hbase : Tendsto (fun i => (Real.exp (-A i) : ℂ)*G i) l
      (𝓝 (Real.exp (-a) : ℂ)) := by
    have hAe : Tendsto (fun i => (Real.exp (-A i) : ℂ)) l
        (𝓝 (Real.exp (-a) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp hA.neg)
    simpa using hAe.mul hG
  have hdiff : Tendsto (fun i => F i-(Real.exp (-A i) : ℂ)*G i) l (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_zero_right]
    exact squeeze_zero (fun i => norm_nonneg _) hbound he
  have H := hdiff.add hbase
  simpa [sub_add_cancel] using H

theorem log_band_exact (N a B : ℝ) (hN : 1 < N) :
    Real.log ((Real.log N)^(-a)/((Real.log N)^B/N)) =
      Real.log N - (a+B)*Real.log (Real.log N) := by
  have hp : 0 < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos hN
  have h1 : 0 < (Real.log N)^(-a) := Real.rpow_pos_of_pos hL _
  have h2 : 0 < (Real.log N)^B := Real.rpow_pos_of_pos hL _
  rw [Real.log_div h1.ne' (div_pos h2 hp).ne',
    Real.log_div h2.ne' hp.ne', Real.log_rpow hL, Real.log_rpow hL]
  ring

theorem normalized_log_band_exact (N a B : ℝ) (hN : 1 < N) :
    Real.log ((Real.log N)^(-a)/((Real.log N)^B/N)) / Real.log N =
      1-(a+B)*(Real.log (Real.log N)/Real.log N) := by
  have hL : (Real.log N) ≠ 0 := (Real.log_pos hN).ne'
  rw [log_band_exact N a B hN]
  field_simp [hL] <;> ring

theorem loglog_div_log_tendsto_zero :
    Tendsto (fun N : ℝ => Real.log (Real.log N)/Real.log N) atTop (𝓝 0) := by
  have H : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using
      (isLittleO_log_rpow_atTop (by norm_num : 0 < (1:ℝ))).tendsto_div_nhds_zero
  exact H.comp Real.tendsto_log_atTop

#print axioms backward_characteristic_limit
#print axioms log_band_exact
#print axioms normalized_log_band_exact
#print axioms loglog_div_log_tendsto_zero

end Vu.DefectTransportLimit
