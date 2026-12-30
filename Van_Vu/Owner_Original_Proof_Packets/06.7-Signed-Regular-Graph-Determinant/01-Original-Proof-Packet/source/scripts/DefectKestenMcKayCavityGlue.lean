import scripts.DefectActualPotentialDeriv
import Mathlib.Tactic

/-! Exact purely-imaginary small-root parameter and potential formula,
to connect the upstream literal Kesten–McKay integral identity to the
Vu centering convention without normalization ambiguity. -/
noncomputable section
open scoped Classical
namespace Vu.DefectKestenMcKayCavityGlue
open Vu.DefectUniformGraphEndpoint Vu.DefectTransportCoefficient Vu.DefectActualPotentialDeriv

def g (d : ℕ) (H : ℝ) : ℂ := (cavityU d H:ℂ)*Complex.I

theorem cavity_quadratic (d : ℕ) (H : ℝ) (hd : 3≤d) (hH : 0<H) :
    H*cavityU d H+((d:ℝ)-1)*(cavityU d H)^2=1 := by
  have hd' : (3:ℝ)≤d := by exact_mod_cast hd
  have hs : 0<Real.sqrt (H^2+4*((d:ℝ)-1)) := Real.sqrt_pos.2 (by nlinarith)
  have h := cavityU_sqrt_relation d H hd hH.le
  have he : (H+Real.sqrt (H^2+4*((d:ℝ)-1)))*cavityU d H=2 := by
    unfold cavityU
    field_simp
  nlinarith

theorem g_ne_zero (d : ℕ) (H : ℝ) (hd : 3≤d) (hH : 0<H) : g d H≠0 := by
  unfold g
  exact mul_ne_zero (by exact_mod_cast (cavityU_pos d H hd hH.le).ne') Complex.I_ne_zero

theorem cavity_small (d : ℕ) (H : ℝ) (hd : 3≤d) (hH : 0<H) :
    ‖Complex.I*(Real.sqrt ((d:ℝ)-1):ℂ)*g d H‖<1 := by
  have hu := cavityU_pos d H hd hH.le
  have hd' : (3:ℝ)≤d := by exact_mod_cast hd
  have hq : 0≤(d:ℝ)-1 := by linarith
  have hs := Real.sq_sqrt hq
  have h := cavity_quadratic d H hd hH
  have hh : 0<H*cavityU d H := mul_pos hH hu
  simp only [g,norm_mul,Complex.norm_I,one_mul,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos hu]
  have hw : (Real.sqrt ((d:ℝ)-1)*cavityU d H)^2<1 := by
    rw [mul_pow,hs]
    linarith
  nlinarith

theorem spectral_point (d : ℕ) (H : ℝ) (hd : 3≤d) (hH : 0<H) :
    -(g d H)⁻¹-(((d:ℝ)-1):ℂ)*g d H=(H:ℂ)*Complex.I := by
  have hq := cavity_quadratic d H hd hH
  have hc : (H:ℂ)*(cavityU d H:ℂ)+(((d:ℝ)-1):ℂ)*(cavityU d H:ℂ)^2=1 := by exact_mod_cast hq
  have hg := g_ne_zero d H hd hH
  apply (mul_right_cancel₀ hg)
  calc
    _ = -1-(((d:ℝ)-1):ℂ)*(g d H)^2 := by
      rw [sub_mul,neg_mul,inv_mul_cancel₀ hg]
      ring
    _ = -1+(((d:ℝ)-1):ℂ)*(cavityU d H:ℂ)^2 := by
      unfold g
      rw [mul_pow,Complex.I_sq]
      ring
    _ = -((H:ℂ)*(cavityU d H:ℂ)) := by linear_combination hc
    _ = _ := by
      unfold g
      rw [mul_mul_mul_comm,Complex.I_mul_I]
      ring

theorem primitive_equals_mckay (d : ℕ) (H : ℝ) (hd : 3≤d) (hH : 0<H) :
    -Real.log ‖g d H‖-((d:ℝ)-2)/2*Real.log ‖1-(g d H)^2‖ = mckayPotential d H := by
  have hu := cavityU_pos d H hd hH.le
  have hnorm : ‖g d H‖=cavityU d H := by simp [g,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu]
  have hsq : 1-(g d H)^2=((1+(cavityU d H)^2:ℝ):ℂ) := by
    unfold g
    rw [mul_pow,Complex.I_sq]
    push_cast
    ring
  rw [hnorm,hsq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rfl

#print axioms cavity_quadratic
#print axioms g_ne_zero
#print axioms cavity_small
#print axioms spectral_point
#print axioms primitive_equals_mckay
end Vu.DefectKestenMcKayCavityGlue
