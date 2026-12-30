module

public import Vu.StubbornUniformBoxes
public import Vu.StubbornClassAssembly
public import Vu.StubbornGridMeasure

@[expose] public section

namespace Vu.StubbornFarIntegral
open MeasureTheory Finset
open scoped BigOperators ENNReal
open Vu.StubbornUniformBoxes Vu.StubbornClassAssembly Vu.StubbornGridMeasure Vu.StubbornShellSelection
noncomputable section

theorem kernel_measurable {k : ℕ} (l u : ℝ) (hlu : l<u) :
    Measurable (fun theta : Fin k → ℝ =>
      ‖Vu.StubbornSincExpansion.uniformInterval l u
        (fun x => ∏ j, (Real.cos (x*theta j):ℂ))‖) := by
  simp_rw [← uniform_integral_eq_interval _ _ hlu]
  have h : Measurable (fun p : (Fin k → ℝ) × ℝ =>
      ∏ j, (Real.cos (p.2*p.1 j):ℂ)) := by fun_prop
  haveI : IsFiniteMeasure (uniformMeasure l u) :=
    ⟨by rw [uniformMeasure_univ _ _ hlu]; exact ENNReal.one_lt_top⟩
  exact (h.stronglyMeasurable.integral_prod_right' (ν := uniformMeasure l u)).measurable.norm

theorem kernel_le_one {k : ℕ} (l u : ℝ) (hlu : l<u) (theta : Fin k → ℝ) :
    ‖Vu.StubbornSincExpansion.uniformInterval l u
      (fun x => ∏ j, (Real.cos (x*theta j):ℂ))‖ ≤ 1 := by
  rw [← uniform_integral_eq_interval _ _ hlu]
  haveI : IsProbabilityMeasure (uniformMeasure l u) := ⟨uniformMeasure_univ _ _ hlu⟩
  let f := fun x : ℝ => ∏ j, (Real.cos (x*theta j):ℂ)
  have hfm : Measurable f := by dsimp [f]; fun_prop
  have hf : ∀ x, ‖f x‖ ≤ 1 := by
    intro x
    simp only [f,norm_prod,Complex.norm_real,Real.norm_eq_abs]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)
  have hi : Integrable f (uniformMeasure l u) :=
    (integrable_const (1:ℝ)).mono' hfm.aestronglyMeasurable (Filter.Eventually.of_forall hf)
  calc
    _ ≤ ∫ x, ‖f x‖ ∂uniformMeasure l u := norm_integral_le_integral_norm _
    _ ≤ ∫ _x : ℝ, (1:ℝ) ∂uniformMeasure l u :=
      integral_mono hi.norm (integrable_const _) hf
    _ = 1 := by simp

theorem far_integrand_nonneg {n k : ℕ} (a b cutoff : ℝ) (l u : Fin n → ℝ)
    (theta : Fin k → ℝ) : 0 ≤ farIntegrand a b cutoff l u theta := by
  unfold farIntegrand
  positivity

theorem far_integrand_integrable {n k : ℕ} (a b cutoff : ℝ) (hb : 0<b)
    (l u : Fin n → ℝ) (hlu : ∀ i, l i<u i) :
    Integrable (farIntegrand (k:=k) a b cutoff l u) := by
  have hphase : Integrable (fun theta : Fin k → ℝ =>
      ∏ j, ‖Vu.StubbornFarMoment.phaseWeight a b cutoff (theta j)‖) :=
    Integrable.fintype_prod (fun j => (Vu.StubbornFarMoment.phaseWeight_integrable a b cutoff hb).norm)
  have hm : Measurable (farIntegrand (k:=k) a b cutoff l u) := by
    unfold farIntegrand
    apply Measurable.mul
    · exact Finset.measurable_prod _ (fun j _ =>
        (Vu.StubbornFarMoment.phaseWeight_measurable a b cutoff).norm.comp (measurable_pi_apply j))
    · exact Finset.measurable_prod _ (fun i _ => kernel_measurable _ _ (hlu i))
  apply hphase.mono' hm.aestronglyMeasurable
  filter_upwards [] with theta
  rw [Real.norm_eq_abs, abs_of_nonneg (far_integrand_nonneg a b cutoff l u theta)]
  unfold farIntegrand
  exact mul_le_of_le_one_right (by positivity)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => kernel_le_one _ _ (hlu i) theta))

theorem grid_cell_integral_bound {k : ℕ} (h : ℝ) (hh : 0<h)
    (F : (Fin k → ℝ) → ℝ) (hF : Integrable F)
    (B : (Fin k → ℤ) → ℝ) (hB : ∀ t theta, theta ∈ gridCell h t → F theta ≤ B t)
    (t : Fin k → ℤ) : (∫ theta in gridCell h t, F theta) ≤ B t*h^k := by
  have hfinite : volume (gridCell h t) ≠ ⊤ := by
    rw [gridCell_volume h hh]; exact ENNReal.ofReal_ne_top
  haveI : IsFiniteMeasure (volume.restrict (gridCell h t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfinite.lt_top⟩
  calc
    _ ≤ ∫ _theta in gridCell h t, B t := by
      apply integral_mono_ae hF.integrableOn (integrable_const _)
      filter_upwards [ae_restrict_mem (gridCell_measurable h t)] with theta ht
      exact hB t theta ht
    _ = _ := by
      rw [setIntegral_const, Measure.real, gridCell_volume h hh, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      ring

/-- Split an integrable nonnegative function into selected grid cells and
an exceptionally small pointwise majorant on the complement. -/
theorem grid_integral_split {k : ℕ} (h : ℝ) (hh : 0<h)
    (F G : (Fin k → ℝ) → ℝ) (hF : Integrable F) (hG : Integrable G)
    (hG0 : ∀ x, 0 ≤ G x) (P : (Fin k → ℤ) → Prop) (Q : ℝ)
    (hsmall : ∀ S : Finset (Fin k → ℤ), (∀ t ∈ S, P t) →
      (∑ t ∈ S, ∫ theta in gridCell h t, F theta) ≤ Q)
    (hlarge : ∀ t theta, theta ∈ gridCell h t → ¬P t → F theta ≤ G theta) :
    (∫ theta, F theta) ≤ Q + ∫ theta, G theta := by
  classical
  let C : (Fin k → ℤ) → Set (Fin k → ℝ) := fun t => if P t then gridCell h t else ∅
  let U := ⋃ t, C t
  have hm : ∀ t, MeasurableSet (C t) := by
    intro t
    by_cases hp : P t <;> simp [C, hp, gridCell_measurable]
  have hd : Pairwise (Function.onFun Disjoint C) := by
    intro t u htu
    change Disjoint (C t) (C u)
    by_cases ht : P t <;> by_cases hu : P u
    · simpa [C, ht, hu] using gridCell_disjoint h hh htu
    all_goals simp [C,ht,hu]
  have hU : MeasurableSet U := MeasurableSet.iUnion hm
  have hs := hasSum_integral_iUnion hm hd (hF.integrableOn (s:=U))
  have hb : (∫ theta in U, F theta) ≤ Q := by
    apply le_of_tendsto hs
    filter_upwards [] with S
    have he : (∑ t ∈ S, ∫ theta in C t, F theta) =
        ∑ t ∈ S.filter P, ∫ theta in gridCell h t, F theta := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : P t <;> simp [C,ht]
    rw [he]
    exact hsmall _ (fun t ht => (Finset.mem_filter.mp ht).2)
  have hbc : (∫ theta in Uᶜ, F theta) ≤ ∫ theta, G theta := by
    calc
      _ ≤ ∫ theta in Uᶜ, G theta := by
        apply integral_mono_ae hF.integrableOn hG.integrableOn
        filter_upwards [ae_restrict_mem hU.compl] with theta ht
        have hcell := mem_selected_gridCell h hh theta
        have hn : ¬P (gridIndex h theta) := by
          intro hp
          apply ht
          apply Set.mem_iUnion.mpr
          exact ⟨gridIndex h theta, by simpa [C,hp] using hcell⟩
        exact hlarge _ _ hcell hn
      _ ≤ _ := setIntegral_le_integral hG (Filter.Eventually.of_forall hG0)
  rw [← integral_add_compl hU hF]
  exact add_le_add hb hbc

theorem gaussian_product_integrable {k : ℕ} (b : ℝ) (hb : 0<b) :
    Integrable (fun theta : Fin k → ℝ => Real.exp (-b*(∑ j, theta j^2))) := by
  have h : (fun theta : Fin k → ℝ => Real.exp (-b*(∑ j, theta j^2))) =
      (fun theta : Fin k → ℝ => ∏ j, Real.exp (-b*(theta j)^2)) := by
    funext theta
    rw [Finset.mul_sum, Real.exp_sum]
  rw [h]
  exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq hb)

theorem gaussian_product_integral {k : ℕ} (b : ℝ) :
    (∫ theta : Fin k → ℝ, Real.exp (-b*(∑ j, theta j^2))) = (Real.sqrt (Real.pi/b))^k := by
  simp_rw [Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod (fun (_ : Fin k) (x : ℝ) => Real.exp (-b*x^2))]
  simp [← neg_mul,integral_gaussian]

theorem far_integrand_zero {n k : ℕ} (a b cutoff : ℝ) (l u : Fin n → ℝ)
    (theta : Fin k → ℝ) (h : ¬ ∀ j, cutoff < |theta j|) :
    farIntegrand a b cutoff l u theta = 0 := by
  classical
  push_neg at h
  obtain ⟨j,hj⟩ := h
  unfold farIntegrand
  have hz : ‖Vu.StubbornFarMoment.phaseWeight a b cutoff (theta j)‖ = 0 := by
    simp [Vu.StubbornFarMoment.phaseWeight,not_lt_of_ge hj]
  rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, zero_mul]

/-- Actual global far integral: finite cell entropy bound plus extreme-shell
Gaussian integral. The only remaining bound is a uniform numerical class
majorant on realized far cells. -/
theorem far_integral_bound {n k : ℕ} (hk : 0<k) (a b cutoff N c s B : ℝ)
    (hN : 0<N) (hc : 0<c) (hs : 0<s) (hb : 2*s^2 ≤ b)
    (hB : 0≤B) (hscale : s/(N*(k:ℝ))≤1)
    (l u : Fin n → ℝ) (hL : ∀ i, c*N ≤ u i-l i)
    (hMajor : ∀ t : Fin k → ℤ, ∀ theta : Fin k → ℝ,
      theta ∈ gridCell (1/(N*(k:ℝ))) t → (∀ j, cutoff < |theta j|) →
      selectedShell hk t <4*k →
      classMajorant n N s (Real.exp (b*(k:ℝ)*(1/(N*(k:ℝ)))^2/4))
        (kernelConstant c) (gridClassLabel hk t) ≤ B) :
    (N*s)^k*(∫ theta : Fin k → ℝ, farIntegrand a b cutoff l u theta) ≤
      (((4*k)*(k+1)*(k+1)*(k+slackLengthMax k+1):ℕ):ℝ)*B +
      (N*s)^k*(Real.sqrt (Real.pi/b))^k*(kernelConstant c/(2:ℝ)^(2*k))^n := by
  classical
  let h : ℝ := 1/(N*(k:ℝ))
  let C := Real.exp (b*(k:ℝ)*h^2/4)
  let D := (kernelConstant c/(2:ℝ)^(2*k))^n
  let F := farIntegrand (k:=k) a b cutoff l u
  let G := fun theta : Fin k → ℝ => Real.exp (-b*(∑ j, theta j^2))*D
  let P := fun t : Fin k → ℤ => selectedShell hk t <4*k ∧
    ∃ theta ∈ gridCell h t, ∀ j, cutoff < |theta j|
  let Q : ℝ := (((4*k)*(k+1)*(k+1)*(k+slackLengthMax k+1):ℕ):ℝ)*B/(N*s)^k
  have hh : 0<h := by dsimp [h]; positivity
  have hb' : 0<b := lt_of_lt_of_le (by positivity : 0<2*s^2) hb
  have hlu : ∀ i, l i<u i := by
    intro i
    have := hL i
    have hp : 0<c*N := mul_pos hc hN
    linarith
  have hF : Integrable F := far_integrand_integrable a b cutoff hb' l u hlu
  have hG : Integrable G := (gaussian_product_integrable (k:=k) b hb').mul_const D
  have hD : 0≤D := by
    dsimp [D]
    apply pow_nonneg
    apply div_nonneg
    · exact kernelConstant_nonneg c hc
    · positivity
  have hG0 (theta : Fin k → ℝ) : 0≤G theta := mul_nonneg (Real.exp_nonneg _) hD
  have hsmall : ∀ S : Finset (Fin k → ℤ), (∀ t ∈ S, P t) →
      (∑ t ∈ S, ∫ theta in gridCell h t, F theta) ≤ Q := by
    intro S hS
    have hmass : ∀ t ∈ S, (∫ theta in gridCell h t,F theta) ≤
        C*h^k*(gridKernelFactor hk c t)^n*
          (∏ i, Vu.StubbornGaussianBlocks.g (s/(N*(k:ℝ))) (t i).natAbs) := by
      intro t ht
      calc
        _ ≤ (C*(gridKernelFactor hk c t)^n*
            (∏ i, Vu.StubbornGaussianBlocks.g (s/(N*(k:ℝ))) (t i).natAbs))*h^k := by
          apply grid_cell_integral_bound h hh F hF
            (fun t => C*(gridKernelFactor hk c t)^n*
              (∏ i, Vu.StubbornGaussianBlocks.g (s/(N*(k:ℝ))) (t i).natAbs))
          intro v theta htheta
          exact actual_far_integrand_cell_bound hk a b cutoff N c s hN hc hb l u hL v theta
            (mem_gridCell_abs_error h hh v theta htheta)
        _ = _ := by ring
    have hM : ∀ t ∈ S, classMajorant n N s C (kernelConstant c) (gridClassLabel hk t) ≤ B := by
      intro t ht
      obtain ⟨hj,theta,hcell,hfar⟩ := hS t ht
      exact hMajor t theta hcell hfar hj
    have hh' := small_shell_finite_sum hk S (fun t ht => (hS t ht).1) n N s C c B
      hN hs (Real.exp_nonneg _) hc hB hscale (fun t => ∫ theta in gridCell h t,F theta) hmass hM
    apply (le_div_iff₀ (by positivity : 0<(N*s)^k)).mpr
    simpa [Q,mul_comm] using hh'
  have hlarge : ∀ t theta, theta ∈ gridCell h t → ¬P t → F theta ≤ G theta := by
    intro t theta hcell hn
    by_cases hfar : ∀ j, cutoff < |theta j|
    · have hj : 4*k ≤ selectedShell hk t := by
        exact Nat.le_of_not_gt (fun hj => hn ⟨hj,theta,hcell,hfar⟩)
      exact actual_far_integrand_extreme_bound hk a b cutoff N c hN hc l u hL t theta
        (mem_gridCell_abs_error h hh t theta hcell) hj
    · change farIntegrand a b cutoff l u theta ≤ G theta
      rw [far_integrand_zero a b cutoff l u theta hfar]
      exact hG0 _
  have hsplit := grid_integral_split h hh F G hF hG hG0 P Q hsmall hlarge
  have hGint : (∫ theta, G theta) = (Real.sqrt (Real.pi/b))^k*D := by
    unfold G
    rw [integral_mul_const,gaussian_product_integral]
  rw [hGint] at hsplit
  calc
    _ ≤ (N*s)^k*(Q+(Real.sqrt (Real.pi/b))^k*D) :=
      mul_le_mul_of_nonneg_left hsplit (by positivity)
    _ = _ := by
      dsimp [Q,D]
      field_simp

#print axioms far_integral_bound

#print axioms grid_integral_split
#print axioms gaussian_product_integrable
#print axioms gaussian_product_integral
#print axioms far_integrand_zero

#print axioms kernel_measurable
#print axioms kernel_le_one
#print axioms far_integrand_integrable
#print axioms grid_cell_integral_bound
end
end Vu.StubbornFarIntegral
