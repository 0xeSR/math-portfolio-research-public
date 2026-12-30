import GSWSeminorm
namespace GSWSeminorm
noncomputable section
open Finset
variable {E Ω : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
variable [Fintype Ω]

def risk (w : Ω → ℝ) (f : Ω → E →ₗ[ℝ] ℝ) (x : E) : ℝ :=
  ∑ s, w s * (f s x)^2

def finiteRisk (p : Seminorm ℝ E) (w : Ω → ℝ) (f : Ω → E →ₗ[ℝ] ℝ) : Prop :=
  ∃ C : ℝ, ∀ x, p x ≤ 1 → risk w f x ≤ C

theorem finiteRisk_iff (p : Seminorm ℝ E) {w : Ω → ℝ} (hw : ∀ s, 0 ≤ w s)
    (f : Ω → E →ₗ[ℝ] ℝ) :
    finiteRisk p w f ↔ ∀ s, 0 < w s → ∀ x, p x = 0 → f s x = 0 := by
  classical
  constructor
  · rintro ⟨C,hC⟩ s hs x hx
    by_contra hne
    let a := w s * (f s x)^2
    have ha : 0 < a := mul_pos hs (sq_pos_of_ne_zero hne)
    obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (C / a))
    have hk1 : 1 < (k:ℝ) := lt_of_le_of_lt (le_max_left ..) hk
    have hkC : C < (k:ℝ) * a := (div_lt_iff₀ ha).mp (lt_of_le_of_lt (le_max_right ..) hk)
    have hball : p ((k:ℝ) • x) ≤ 1 := by rw [map_smul_eq_mul,hx,mul_zero]; norm_num
    have ht := hC _ hball
    have hsingle : w s * (f s ((k:ℝ) • x))^2 ≤ risk w f ((k:ℝ) • x) := by
      unfold risk
      exact Finset.single_le_sum (f := fun t => w t * (f t ((k:ℝ) • x))^2) (fun t _ => mul_nonneg (hw t) (sq_nonneg _)) (mem_univ s)
    have heq : w s * (f s ((k:ℝ) • x))^2 = (k:ℝ)^2 * a := by
      simp [map_smul,a]; ring
    rw [heq] at hsingle
    have hmul : (k:ℝ) * a ≤ (k:ℝ)^2 * a := by
      apply mul_le_mul_of_nonneg_right _ ha.le
      nlinarith
    exact (not_lt_of_ge (hsingle.trans ht)) (hkC.trans_le hmul)
  · intro h
    have bound (s : Ω) : ∃ C : ℝ, 0 < C ∧
        ∀ x : E, w s * (f s x)^2 ≤ w s * (C*p x)^2 := by
      by_cases hs : 0 < w s
      · obtain ⟨C,hC,hf⟩ := functional_bound p (f s) (h s hs)
        refine ⟨C,hC,fun x => mul_le_mul_of_nonneg_left ?_ (hw s)⟩
        have hb := hf x
        have hp := apply_nonneg p x
        have habs : |f s x|^2 = (f s x)^2 := sq_abs _
        nlinarith [abs_nonneg (f s x), mul_nonneg hC.le hp]
      · refine ⟨1,by norm_num,fun x => ?_⟩
        have hzs : w s = 0 := le_antisymm (le_of_not_gt hs) (hw s)
        simp [hzs]
    choose C hC hB using bound
    refine ⟨∑ s, w s * (C s)^2,fun x hx => ?_⟩
    unfold risk
    apply Finset.sum_le_sum
    intro s _
    apply (hB s x).trans
    apply mul_le_mul_of_nonneg_left _ (hw s)
    have hp := apply_nonneg p x
    have hc := hC s
    have hcmp : C s * p x ≤ C s := by
      nlinarith [mul_le_mul_of_nonneg_left hx hc.le]
    nlinarith [mul_nonneg hc.le hp]
#print axioms finiteRisk_iff
end
end GSWSeminorm
