module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Vu.PortSupport

@[expose] public section

/-! Exact Gaussian grid-scale constants for b=n/2, s=sqrt(n)/2. -/
namespace Vu.StubbornFarScale
noncomputable section

theorem far_scale_constants (n k : ℕ) (h cstar N : ℝ)
    (hn : 0<n) (hk : 0<k) (hh : 0<h) (hhn : h^2=(n:ℝ))
    (hc : 0<cstar) (hN : 0<N) (hcN : cstar*h≤N)
    (hcut : N/(2:ℝ)^n≤1/(n:ℝ)^90) (hnk : n≤k^2)
    (hkstar : 1/(2*cstar)≤(k:ℝ)) :
    Real.exp (((n:ℝ)/2)*(k:ℝ)/(N*(k:ℝ))^2/4) ≤ Real.exp (1/(8*cstar^2)) ∧
    Real.sqrt (Real.pi/((n:ℝ)/2)) ≤ 2/(h/2) ∧ N≤(2:ℝ)^n ∧
    (h/2)/(N*(k:ℝ))≤1 ∧ (h/2)/(k:ℝ)≤1 := by
  have hkpos : (0:ℝ)<k := by exact_mod_cast hk
  have hk1 : (1:ℝ)≤k := by exact_mod_cast hk
  have hnpos : (0:ℝ)<n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply Real.exp_le_exp.mpr
    have heq : (((n:ℝ)/2)*(k:ℝ)/(N*(k:ℝ))^2/4) = (h/N)^2/(8*(k:ℝ)) := by
      rw [← hhn]
      field_simp [hN.ne',hkpos.ne']
      ring
    rw [heq]
    have hratio : h/N≤1/cstar := (div_le_div_iff₀ hN hc).mpr (by simpa [mul_comm] using hcN)
    have hsq : (h/N)^2≤(1/cstar)^2 := sq_le_sq' (by linarith [show 0≤h/N by positivity,show 0≤1/cstar by positivity]) hratio
    calc
      _ ≤ (1/cstar)^2/(8*(k:ℝ)) := div_le_div_of_nonneg_right hsq (by positivity)
      _ ≤ (1/cstar)^2/8 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = _ := by ring
  · have hu : 0≤Real.pi/((n:ℝ)/2) := by positivity
    have hs : 0≤2/(h/2) := by positivity
    apply le_of_sq_le_sq _ hs
    rw [Real.sq_sqrt hu, ← hhn]
    apply (div_le_iff₀ (by positivity : 0<h^2/2)).2
    have he : (2/(h/2))^2*(h^2/2)=8 := by field_simp [hh.ne'] <;> ring
    rw [he]
    linarith [Real.pi_lt_four]
  · have hpow : 1≤(n:ℝ)^90 := one_le_pow₀ hn1
    have hi : 1/(n:ℝ)^90≤1 := (div_le_iff₀ (by positivity)).2 (by simpa using hpow)
    exact (div_le_iff₀ (by positivity : 0<(2:ℝ)^n)).mp (hcut.trans hi) |>.trans_eq (one_mul _)
  · apply (div_le_iff₀ (by positivity : 0<N*(k:ℝ))).2
    have hkprod := (div_le_iff₀ (by positivity : 0<2*cstar)).mp hkstar
    have hnprod := mul_le_mul_of_nonneg_right hcN hkpos.le
    nlinarith only [hkprod,hnprod,mul_nonneg (show 0≤h by positivity) (show 0≤(k:ℝ)* (2*cstar)-1 by linarith)]
  · apply (div_le_iff₀ hkpos).2
    have hnkR : (n:ℝ)≤(k:ℝ)^2 := by exact_mod_cast hnk
    have hhk : h≤(k:ℝ) := le_of_sq_le_sq (by rw [hhn]; exact hnkR) hkpos.le
    linarith

#print axioms far_scale_constants
end
end Vu.StubbornFarScale
