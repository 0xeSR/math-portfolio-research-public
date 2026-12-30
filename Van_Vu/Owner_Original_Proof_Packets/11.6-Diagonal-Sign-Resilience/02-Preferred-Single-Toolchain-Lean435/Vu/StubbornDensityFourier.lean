module

public import Vu.StubbornFourierFinite
public import Vu.StubbornJitterCells
public import Vu.StubbornFarMoment

@[expose] public section

namespace Vu.StubbornDensityFourier
open MeasureTheory Finset Complex
open scoped BigOperators
open Vu.StubbornFourierFinite Vu.StubbornJitterCells Vu.StubbornRoundingSlabs
noncomputable section

def fullKernel {n : ℕ} (a b : ℝ) (z : Fin n → ℝ) (theta : ℝ) : ℂ :=
  Complex.exp (I * (a:ℂ) * (theta:ℂ)) * Complex.exp (-(b:ℂ)*(theta:ℂ)^2) *
      ∏ i, (Real.cos (z i*theta):ℂ)

theorem cos_pair (z theta : ℝ) :
    Complex.exp (I*(z:ℂ)*(theta:ℂ)) + Complex.exp (-(I*(z:ℂ)*(theta:ℂ))) =
      2*(Real.cos (z*theta):ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  push_cast
  rw [show (z:ℂ)*(theta:ℂ)*I = I*(z:ℂ)*(theta:ℂ) by ring]
  ring

theorem fullKernel_integrable {n : ℕ} (a b : ℝ) (hb : 0<b) (z : Fin n → ℝ) :
    Integrable (fullKernel a b z) := by
  have hdom := integrable_exp_neg_mul_sq hb
  apply hdom.mono'
  · exact (by unfold fullKernel; fun_prop : Measurable (fullKernel a b z)).aestronglyMeasurable
  · filter_upwards [] with theta
    unfold fullKernel
    simp only [norm_mul,norm_prod,Complex.norm_exp]
    have hI : (I*(a:ℂ)*(theta:ℂ)).re = 0 := by simp
    have hB : (-(b:ℂ)*(theta:ℂ)^2).re = -b*theta^2 := by norm_cast
    rw [hI,hB,Real.exp_zero,one_mul]
    have hprod : (∏ i, ‖(Real.cos (z i*theta):ℂ)‖) ≤ 1 :=
      prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => by
        simpa only [Complex.norm_real,Real.norm_eq_abs] using Real.abs_cos_le_one (z i*theta))
    exact mul_le_of_le_one_right (Real.exp_nonneg _) hprod

theorem normalized_gaussian_factor (h : ℝ) (hh : 0<h) :
    ((Real.pi:ℂ)/((h^2/2:ℝ):ℂ))^(1/2:ℂ) =
      ((2*Real.pi/(Real.sqrt (2*Real.pi)*h):ℝ):ℂ) := by
  have hhalf : (1/2:ℂ) = ((1/2:ℝ):ℂ) := by norm_num
  rw [← Complex.ofReal_div,hhalf,← Complex.ofReal_cpow (by positivity : 0≤Real.pi/(h^2/2)) (1/2:ℝ)]
  rw [← Real.sqrt_eq_rpow]
  congr 1
  have hp : 0<2*Real.pi := by positivity
  have hs : 0<Real.sqrt (2*Real.pi) := Real.sqrt_pos.2 hp
  have he : Real.pi/(h^2/2) = (Real.sqrt (2*Real.pi)/h)^2 := by
    rw [div_pow,Real.sq_sqrt hp.le]
    field_simp <;> ring
  rw [he,Real.sqrt_sq (by positivity)]
  apply (div_eq_div_iff hh.ne' (mul_ne_zero hs.ne' hh.ne')).2
  calc
    _ = (Real.sqrt (2*Real.pi))^2*h := by ring
    _ = _ := by rw [Real.sq_sqrt hp.le]

theorem density_fourier_angular {n : ℕ} (h : ℝ) (hh : 0<h)
    (z : Fin n → ℝ) (t : ℝ) :
    (∫ theta : ℝ, fullKernel (-t) (h^2/2) z theta) =
      ((2*Real.pi*smoothedDensity h z t : ℝ):ℂ) := by
  have hb : 0<(((h^2/2:ℝ):ℂ)).re := by change 0 < h^2/2; positivity
  have ht := gaussian_sign_transform ((h^2/2:ℝ):ℂ) ((-t:ℝ):ℂ) hb (fun i => (z i:ℂ))
  simp_rw [cos_pair] at ht
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at ht
  have hl : (∫ θ : ℝ, ((2:ℂ)^n * ∏ i, (Real.cos (z i*θ):ℂ)) *
        Complex.exp (I*((-t:ℝ):ℂ)*θ) *
        Complex.exp (-((h^2/2:ℝ):ℂ)*(θ:ℂ)^2)) =
      (2:ℂ)^n*(∫ θ : ℝ, fullKernel (-t) (h^2/2) z θ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with θ
    unfold fullKernel
    ring
  rw [hl] at ht
  have hsign (s : Fin n → Bool) : ∑ i, signed (s i) (z i:ℂ) = (X z s:ℂ) := by
    unfold X
    push_cast
    apply sum_congr rfl
    intro i _
    cases hs : s i <;> simp [signed,sgn,hs]
  simp_rw [hsign,normalized_gaussian_factor h hh] at ht
  have hexp (s : Fin n → Bool) :
      -((((-t:ℝ):ℂ)+(X z s:ℂ))^2)/(4*((h^2/2:ℝ):ℂ)) =
        ((-((X z s-t)^2)/(2*h^2):ℝ):ℂ) := by
    push_cast
    ring
  simp_rw [hexp,← Complex.ofReal_exp,← Complex.ofReal_mul,← Complex.ofReal_sum] at ht
  apply (mul_left_cancel₀ (pow_ne_zero n (by norm_num : (2:ℂ) ≠ 0)))
  rw [ht]
  have hre : (∑ i, 2 * Real.pi / (Real.sqrt (2 * Real.pi) * h) * Real.exp (-(X z i-t)^2/(2*h^2))) =
      (2:ℝ)^n*(2*Real.pi*smoothedDensity h z t) := by
    unfold smoothedDensity cubeAvg
    rw [Fintype.card_fin, ← Finset.mul_sum]
    field_simp <;> ring
  exact_mod_cast hre

theorem density_three_ranges {n : ℕ} (h : ℝ) (hh : 0<h)
    (z : Fin n → ℝ) (t a b : ℝ) (ha : 0<a) (hab : a<b) :
    2*Real.pi*smoothedDensity h z t ≤
      (∫ θ in Set.Icc (-a) a, ∏ i, |Real.cos (z i*θ)|) +
      2*(∫ θ in a..b, ∏ i, |Real.cos (z i*θ)|) +
      ‖∫ θ : ℝ, Vu.StubbornFarMoment.phaseWeight (-t) (h^2/2) b θ *
               ∏ i, (Real.cos (z i*θ):ℂ)‖ := by
  let f := fullKernel (-t) (h^2/2) z
  let g := fun θ : ℝ => ∏ i, |Real.cos (z i*θ)|
  let S := Set.Icc (-b) b
  have hb : 0<b := ha.trans hab
  have hfi : Integrable f := fullKernel_integrable _ _ (by positivity) _
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hg0 : ∀ θ, 0≤g θ := fun θ => prod_nonneg (fun _ _ => abs_nonneg _)
  have hnorm : ∀ θ, ‖f θ‖ ≤ g θ := by
    intro θ
    unfold f fullKernel g
    simp only [norm_mul,norm_prod,Complex.norm_exp]
    have he1 : (I*((-t:ℝ):ℂ)*(θ:ℂ)).re=0 := by simp
    have he2 : (-((h^2/2:ℝ):ℂ)*(θ:ℂ)^2).re= -(h^2/2)*θ^2 := by norm_cast
    rw [he1,he2,Real.exp_zero,one_mul]
    simp only [Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (hg0 θ) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg θ,sq_nonneg h]))
  have hFar : (∫ θ in Sᶜ, f θ) =
      ∫ θ : ℝ, Vu.StubbornFarMoment.phaseWeight (-t) (h^2/2) b θ *
                     ∏ i, (Real.cos (z i*θ):ℂ) := by
    rw [← integral_indicator measurableSet_Icc.compl]
    apply integral_congr_ae
    filter_upwards [] with θ
    have he : θ ∈ Sᶜ ↔ b < |θ| := by
      change ¬(-b≤θ ∧ θ≤b) ↔ b < |θ|
      rw [← abs_le]
      exact not_le
    by_cases hθ : b < |θ|
    · rw [Set.indicator_of_mem (he.mpr hθ)]
      simp [f,fullKernel,Vu.StubbornFarMoment.phaseWeight,hθ]
    · rw [Set.indicator_of_notMem (fun ht => hθ (he.mp ht))]
      simp [Vu.StubbornFarMoment.phaseWeight,hθ]
  have hpos : 0≤2*Real.pi*smoothedDensity h z t := by
    unfold smoothedDensity
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (cubeAvg_nonneg _ (fun _ => Real.exp_nonneg _)))
  have hsym : (∫ θ in -b..-a, g θ) = ∫ θ in a..b, g θ := by
    rw [← intervalIntegral.integral_comp_neg]
    apply intervalIntegral.integral_congr
    intro θ _
    simp [g,mul_neg,Real.cos_neg]
  have hsplit : (∫ θ in S, g θ) =
      (∫ θ in Set.Icc (-a) a, g θ)+2*(∫ θ in a..b,g θ) := by
    unfold S
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -b≤b)]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -a≤a)]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ:=volume) (-b) (-a)) (hg.intervalIntegrable (μ:=volume) (-a) a)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ:=volume) (-b) a) (hg.intervalIntegrable (μ:=volume) a b)
    linarith
  calc
    _ = ‖∫ θ, f θ‖ := by
      rw [show (∫ θ,f θ) = ((2*Real.pi*smoothedDensity h z t:ℝ):ℂ) from
        density_fourier_angular h hh z t,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hpos]
    _ = ‖(∫ θ in S,f θ)+(∫ θ in Sᶜ,f θ)‖ := by
      rw [integral_add_compl measurableSet_Icc hfi]
    _ ≤ ‖∫ θ in S,f θ‖+‖∫ θ in Sᶜ,f θ‖ := norm_add_le _ _
    _ ≤ (∫ θ in S,g θ)+‖∫ θ in Sᶜ,f θ‖ := by
      apply add_le_add_left
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono hfi.integrableOn.norm hg.integrableOn_Icc hnorm)
    _ = _ := by rw [hsplit,hFar]

#print axioms density_three_ranges
#print axioms density_fourier_angular
#print axioms fullKernel_integrable
end
end Vu.StubbornDensityFourier
