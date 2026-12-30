import Gadget
import Mathlib.Analysis.SpecialFunctions.Exp
open scoped BigOperators
namespace ThermalWitness
noncomputable section

theorem tail_probability_upper {I : Type*} [Fintype I] (E : I→ℝ)
    (B : Finset I) (g β δ : ℝ) (Z : ℝ) (hβ : 0≤β)
    (hg : ∀i∈B,g+δ≤E i) (hZ : Real.exp (-β*g)≤Z) :
    (∑i∈B,Real.exp (-β*E i))/Z≤(B.card:ℝ)*Real.exp (-β*δ) := by
  have hpos : 0<Z := lt_of_lt_of_le (Real.exp_pos _) hZ
  have hsum : (∑i∈B,Real.exp (-β*E i))≤(B.card:ℝ)*Real.exp (-β*(g+δ)) := by
    rw [←nsmul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (hg i hi) hβ]
  apply (div_le_iff₀ hpos).2
  apply le_trans hsum
  have he : -β*(g+δ)=-β*g+-β*δ := by ring
  rw [he,Real.exp_add]
  have hh := mul_le_mul_of_nonneg_right hZ (Real.exp_nonneg (-β*δ))
  have hh' := mul_le_mul_of_nonneg_left hh (show 0≤(B.card:ℝ) by positivity)
  nlinarith

theorem low_band_ratio (p Z u β z : ℝ) (n L : ℕ) (hz : 0<z)
    (hp : p≤(2:ℝ)^n*Real.exp (β*u))
    (hZ : (2:ℝ)^n*Real.exp (-β*u)*z^L≤Z) :
    p/Z≤Real.exp (2*β*u)/z^L := by
  have hbase : 0<(2:ℝ)^n*Real.exp (-β*u)*z^L := by positivity
  have hpos : 0<Z := lt_of_lt_of_le hbase hZ
  apply le_trans ((div_le_div_iff_of_pos_right hpos).2 hp)
  have hnum : 0≤(2:ℝ)^n*Real.exp (β*u) := by positivity
  apply le_trans (div_le_div_of_nonneg_left hnum hbase hZ)
  apply le_of_eq
  have he : Real.exp (2*β*u)*Real.exp (-β*u)=Real.exp (β*u) := by
    rw [←Real.exp_add]; congr 1;ring
  apply (div_eq_div_iff (ne_of_gt hbase) (ne_of_gt (pow_pos hz L))).2
  rw [←he]
  ring

#print axioms tail_probability_upper
#print axioms low_band_ratio
end
end ThermalWitness
