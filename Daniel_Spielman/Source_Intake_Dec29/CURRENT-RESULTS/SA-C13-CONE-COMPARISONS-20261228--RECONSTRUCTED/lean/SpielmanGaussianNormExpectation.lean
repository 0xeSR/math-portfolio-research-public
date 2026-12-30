module
public import SpielmanGaussianNormNet
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
@[expose] public section

namespace GaussianNorm
open MeasureTheory Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- A numerical bound on the exponential packing sum, using only e ≥ 2. -/
lemma packing_exp_le_one (d : ℕ) (hd : 0 < d) (k : ℕ) (hk : k ≤ 5^d) :
    2*(k:ℝ)^2 * Real.exp ((d:ℝ)/2 - 7*d) ≤ 1 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h2e : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have h64 : (64:ℝ) ≤ Real.exp 6 := by
    calc
      (64:ℝ) = 2^6 := by norm_num
      _ ≤ (Real.exp 1)^6 := pow_le_pow_left₀ (by norm_num) h2e _
      _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
  have hdexp : (64:ℝ)^d ≤ Real.exp (6*d) := by
    calc _ ≤ (Real.exp 6)^d := pow_le_pow_left₀ (by norm_num) h64 _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hkc : (k:ℝ) ≤ (5:ℝ)^d := by exact_mod_cast hk
  have hd2 : (2:ℝ) ≤ (2:ℝ)^d := by
    exact le_self_pow₀ (by norm_num) (by omega)
  have hprod : 2*(k:ℝ)^2 ≤ (64:ℝ)^d := by
    calc
      2*(k:ℝ)^2 ≤ (2:ℝ)^d*((5:ℝ)^d)^2 := by gcongr
      _ = (50:ℝ)^d := by rw [← pow_mul, Nat.mul_comm d 2, pow_mul, ← mul_pow]; norm_num
      _ ≤ (64:ℝ)^d := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    2*(k:ℝ)^2 * Real.exp ((d:ℝ)/2-7*d)
        ≤ Real.exp (6*d) * Real.exp (-6*d) := by
          apply mul_le_mul (hprod.trans hdexp) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add]; ring_nf; simp

/-- Finite-dimensional operator expectation from uniformly subgaussian scalar
bilinear forms. No independence of different test forms is needed. -/
theorem expected_norm_of_mgf (T : Ω → E →L[ℝ] E)
    (hdim : 0 < Module.finrank ℝ E)
    (hm : AEStronglyMeasurable (fun ω => ‖T ω‖) μ)
    (hmgf : ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ t : ℝ,
      Integrable (fun ω => Real.exp (t * ⟪y,T ω x⟫_ℝ)) μ ∧
      (∫ ω, Real.exp (t * ⟪y,T ω x⟫_ℝ) ∂μ) ≤ Real.exp (t^2/2)) :
    Integrable (fun ω => ‖T ω‖) μ ∧
    (∫ ω, ‖T ω‖ ∂μ) ≤ 32 * Real.sqrt (Module.finrank ℝ E : ℝ) := by
  classical
  obtain ⟨s,hcard,hball,hcover⟩ := exists_half_net (E := E)
  let d := Module.finrank ℝ E
  let t : ℝ := Real.sqrt d
  have hd0 : (0:ℝ) < d := by exact_mod_cast hdim
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have ht0 : 0 < t := Real.sqrt_pos.2 hd0
  have htsq : t^2 = d := Real.sq_sqrt hd0.le
  let F : (E × E) → Ω → ℝ := fun p ω =>
    Real.exp (t * ⟪p.2,T ω p.1⟫_ℝ - 7*d) +
    Real.exp (-t * ⟪p.2,T ω p.1⟫_ℝ - 7*d)
  let Z : Ω → ℝ := fun ω => ∑ p ∈ s ×ˢ s, F p ω
  have hFn (p : E × E) (ω : Ω) : 0 ≤ F p ω := by
    dsimp [F]; positivity
  have hZn (ω : Ω) : 0 ≤ Z ω := Finset.sum_nonneg (fun p _ => hFn p ω)
  have hZpoint (ω : Ω) (p : E × E) (hp : p ∈ s ×ˢ s) :
      t*|⟪p.2,T ω p.1⟫_ℝ| - 7*d ≤ Z ω := by
    have hh := Finset.single_le_sum (s := s ×ˢ s) (f := fun p => F p ω)
      (fun p _ => hFn p ω) hp
    calc
      _ ≤ Real.exp (t*|⟪p.2,T ω p.1⟫_ℝ|-7*d) := by linarith [Real.add_one_le_exp (t*|⟪p.2,T ω p.1⟫_ℝ|-7*d)]
      _ ≤ F p ω := by
        dsimp [F]
        by_cases h : 0 ≤ ⟪p.2,T ω p.1⟫_ℝ
        · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (Real.exp_nonneg _)
        · rw [abs_of_neg (lt_of_not_ge h)]
          rw [mul_neg,← neg_mul]
          exact le_add_of_nonneg_left (Real.exp_nonneg _)
      _ ≤ Z ω := hh
  have hbound (ω : Ω) : ‖T ω‖ ≤ 4/t*(7*d+Z ω) := by
    have hn : 0 ≤ (7*d+Z ω)/t := by positivity
    have hproj : ∀ x ∈ s, ∀ y ∈ s, |⟪y,T ω x⟫_ℝ| ≤ (7*d+Z ω)/t := by
      intro x hx y hy
      apply (le_div_iff₀ ht0).2
      have h := hZpoint ω (x,y) (mem_product.mpr ⟨hx,hy⟩)
      dsimp at h
      linarith
    have hh := operator_net_bound s hcover (T ω) hn hproj
    convert hh using 1 <;> ring
  have hFint (p : E × E) (hp : p ∈ s ×ˢ s) : Integrable (F p) μ := by
    obtain ⟨hp1,hp2⟩ := mem_product.mp hp
    have h1 := (hmgf p.1 p.2 (hball _ hp1) (hball _ hp2) t).1
    have h2 := (hmgf p.1 p.2 (hball _ hp1) (hball _ hp2) (-t)).1
    have hsum := (h1.const_mul (Real.exp (-7*d))).add (h2.const_mul (Real.exp (-7*d)))
    convert hsum using 1
    ext ω
    simp only [F, Pi.add_apply]
    rw [← Real.exp_add,← Real.exp_add]
    congr 2 <;> ring
  have hZint : Integrable Z μ := integrable_finset_sum _ hFint
  have hFexpect (p : E × E) (hp : p ∈ s ×ˢ s) :
      (∫ ω, F p ω ∂μ) ≤ 2 * Real.exp (t^2/2 - 7*d) := by
    obtain ⟨hp1,hp2⟩ := mem_product.mp hp
    have h1 := hmgf p.1 p.2 (hball _ hp1) (hball _ hp2) t
    have h2 := hmgf p.1 p.2 (hball _ hp1) (hball _ hp2) (-t)
    have hEq (u : ℝ) (ω : Ω) :
      Real.exp (u*⟪p.2,T ω p.1⟫_ℝ - 7*d) =
        Real.exp (-7*d) * Real.exp (u*⟪p.2,T ω p.1⟫_ℝ) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [F,hEq]
    rw [integral_add (h1.1.const_mul _) (h2.1.const_mul _),integral_const_mul,integral_const_mul]
    have hle1 := mul_le_mul_of_nonneg_left h1.2 (Real.exp_nonneg (-7*d))
    have hle2 := mul_le_mul_of_nonneg_left h2.2 (Real.exp_nonneg (-7*d))
    rw [neg_sq] at hle2
    rw [← Real.exp_add] at hle1 hle2
    have heq : (-7:ℝ)*(d:ℝ) + t^2/2 = t^2/2 - 7*d := by ring
    rw [heq] at hle1 hle2
    linarith
  have hZexpect : (∫ ω, Z ω ∂μ) ≤ 1 := by
    unfold Z
    rw [integral_finset_sum _ hFint]
    calc
      _ ≤ ∑ p ∈ s ×ˢ s, 2*Real.exp (t^2/2-7*d) := Finset.sum_le_sum hFexpect
      _ = 2*(s.card:ℝ)^2*Real.exp ((d:ℝ)/2-7*d) := by
        rw [htsq]
        simp [Finset.card_product, pow_two]
        ring
      _ ≤ 1 := packing_exp_le_one d hdim s.card hcard
  have hdom : Integrable (fun ω => 4/t*(7*d+Z ω)) μ :=
    ((integrable_const (7*(d:ℝ))).add hZint).const_mul (4/t)
  have hTInt : Integrable (fun ω => ‖T ω‖) μ :=
    hdom.mono' hm (Filter.Eventually.of_forall (fun ω => by
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using hbound ω))
  refine ⟨hTInt, ?_⟩
  calc
    (∫ ω, ‖T ω‖ ∂μ) ≤ ∫ ω, 4/t*(7*d+Z ω) ∂μ :=
      integral_mono hTInt hdom hbound
    _ = 4/t*(7*d + ∫ ω, Z ω ∂μ) := by
      rw [integral_const_mul,integral_add (integrable_const _) hZint]
      simp
    _ ≤ 4/t*(7*d+1) := by gcongr
    _ ≤ 32*t := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ ht0).mpr
      have h := htsq
      nlinarith
end GaussianNorm
end

