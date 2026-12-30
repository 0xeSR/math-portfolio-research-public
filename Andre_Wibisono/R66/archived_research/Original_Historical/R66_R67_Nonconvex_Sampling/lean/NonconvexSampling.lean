import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
open scoped BigOperators
namespace NonconvexSampling
noncomputable section
theorem lazy_spectral_comparison (lam : ℝ) (hl : -1≤lam) (hu : lam≤1) :
    (1-lam)/2≤1-((1+lam)/2)^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0≤1+lam by linarith)]

theorem weak_poincare_step (v M h C τ E δ : ℝ) (hC : 0<C+h) (hτ : 0<τ)
    (hδ : M^2*δ=h*v/(C+h))
    (hineq : h/(C+h)*v≤E/τ+M^2*δ/2) :
    τ*h*v/(2*(C+h))≤E := by
  rw [hδ, div_mul_eq_mul_div] at hineq
  apply (le_of_mul_le_mul_right _ (show 0<2*(C+h) by positivity))
  have hh : h*v/(C+h)/2≤E/τ := by linarith only [hineq]
  have H := (le_div_iff₀ hτ).1 hh
  have H2 := mul_le_mul_of_nonneg_right H (show 0≤2*(C+h) by positivity)
  field_simp at H2 ⊢
  nlinarith

theorem inverse_recurrence_step (v w c : ℝ) (hv : 0<v) (hw : 0<w) (hc : 0≤c)
    (h : w≤v-c*v^2) : c≤1/w-1/v := by
  have h1 : w≤v := by nlinarith [mul_nonneg hc (sq_nonneg v)]
  have h2 : 0<v*w := mul_pos hv hw
  rw [show (1:ℝ)/w-1/v=(v-w)/(v*w) by field_simp]
  apply (le_div_iff₀ h2).2
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg hc hv.le)]

theorem inverse_recurrence_telescope (v : ℕ→ℝ) (c : ℝ) (n : ℕ)
    (h : ∀ i<n,c≤1/v (i+1)-1/v i) :
    (n:ℝ)*c≤1/v n-1/v 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have H:=ih (fun i hi=>h i (by omega))
    have J:=h n (by omega)
    push_cast
    linarith

theorem inverse_recurrence_final (v c T ε : ℝ) (hv : 0<v) (_hc : 0<c) (_hT : 0<T) (hε : 0<ε)
    (h1 : c*T≤1/v) (h2 : 1/(4*ε^2)≤c*T) : v≤4*ε^2 := by
  apply (le_of_mul_le_mul_right _ (show 0<1/(4*ε^2) by positivity))
  have H : 1/(4*ε^2)≤1/v := h2.trans h1
  rw [div_le_div_iff₀ (show 0<4*ε^2 by positivity) hv] at H
  have h : 4*ε^2≠0 := by positivity
  field_simp
  linarith

theorem low_acceptance_split (a b δ : ℝ) (h1 : a≤δ/2) (h2 : b≤δ/2) :
    a+b≤δ := by linarith

theorem cutoff_radius (n x : ℝ) (_hn : 0≤n) (_hx : 0≤x) :
    Real.sqrt (2*n)+Real.sqrt (2*x) ≤ 2*Real.sqrt (2*max n x) := by
  have H1:=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_max_left n x) (by norm_num : (0:ℝ)≤2))
  have H2:=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_max_right n x) (by norm_num : (0:ℝ)≤2))
  linarith

theorem positive_log_control (B L : ℝ) (hB : 0<B) (hL : 1≤L)
    (hlog : Real.log B≤L) : Real.log (B*L)≤2*L := by
  have hLp : 0<L := by linarith
  rw [Real.log_mul hB.ne' hLp.ne']
  have H:=Real.log_le_sub_one_of_pos hLp
  linarith

theorem corrected_ratio_control (C h L β n : ℝ) (hC : 0<C) (hL : 1≤L) (hβ : 0<β) (hn : 0<n)
    (hh : h=min C (1/(4*n^2*β^2*L))) :
    (C+h)/h ≤ (2+4*n^2*β^2*C)*L := by
  have hd : 0<4*n^2*β^2*L := by positivity
  rcases le_total C (1/(4*n^2*β^2*L)) with H|H
  · rw [hh,min_eq_left H]
    have h : (C+C)/C=2 := by field_simp;ring
    rw [h]
    nlinarith [mul_nonneg (show 0≤4*n^2*β^2*C by positivity) (show 0≤L by linarith)]
  · rw [hh,min_eq_right H]
    have h : (C+1/(4*n^2*β^2*L))/(1/(4*n^2*β^2*L))=C*(4*n^2*β^2*L)+1 := by
      field_simp
    rw [h]
    nlinarith

theorem tv_from_chisq (v ε : ℝ) (_hv : 0≤v) (he : 0≤ε) (h : v≤4*ε^2) :
    Real.sqrt v/2≤ε := by
  have h1 := Real.sqrt_le_sqrt h
  have h2 : Real.sqrt (4*ε^2)=2*ε := by
    rw [show 4*ε^2=(2*ε)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [h2] at h1
  linarith

theorem finite_split_domination {ι : Type*} [Fintype ι] (a b : ι→ℝ) (τ : ℝ)
    (_hτ : 0<τ) (h : ∀ i,a i≤b i/τ) :
    ∑ i,a i≤(∑ i,b i)/τ := by
  rw [Finset.sum_div]
  exact Finset.sum_le_sum (fun i _=>h i)

#print axioms lazy_spectral_comparison
#print axioms weak_poincare_step
#print axioms inverse_recurrence_step
#print axioms inverse_recurrence_telescope
#print axioms inverse_recurrence_final
#print axioms low_acceptance_split
#print axioms cutoff_radius
#print axioms positive_log_control
#print axioms corrected_ratio_control
#print axioms tv_from_chisq
#print axioms finite_split_domination
end
end NonconvexSampling
