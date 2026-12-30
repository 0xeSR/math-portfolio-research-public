import GSWSeminormPopulation
namespace GSWSeminorm
noncomputable section
open Finset
variable {ι Ω : Type} [Fintype ι] [Nonempty ι] [Fintype Ω]

theorem populationVariance_unbounded_direction (π : ι → ℝ) (s : Ω → Assign ι)
    (w : Ω → ℝ) (hw : law w) (C : ℝ)
    (hC : ∀ x, populationVariance x ≤ 1 →
      (∑ j, w j*(htEstimate π (s j) x-ate x)^2) ≤ C)
    (j : Ω) (hj : 0 < w j) (a b : ℝ) :
    htError π (s j) (constantOut a b) = 0 := by
  classical
  by_contra hne
  let x : Outcome ι := constantOut a b
  let f := htError π (s j)
  let d := w j * (f x)^2
  have hd : 0 < d := mul_pos hj (sq_pos_of_ne_zero hne)
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (C / d))
  have hk1 : 1 < (k:ℝ) := lt_of_le_of_lt (le_max_left ..) hk
  have hkC : C < (k:ℝ)*d := (div_lt_iff₀ hd).mp (lt_of_le_of_lt (le_max_right ..) hk)
  have hz : populationVariance ((k:ℝ) • x) = 0 :=
    (variance_zero_iff _).mpr ⟨(k:ℝ)*a,(k:ℝ)*b,rfl⟩
  have ht := hC ((k:ℝ) • x) (hz.le.trans (by norm_num))
  simp only [← htError_eq] at ht
  have hsingle : w j * (f ((k:ℝ) • x))^2 ≤
      ∑ t, w t * (htError π (s t) ((k:ℝ) • x))^2 := by
    exact single_le_sum (f := fun t => w t * (htError π (s t) ((k:ℝ) • x))^2)
      (fun t _ => mul_nonneg (hw.1 t) (sq_nonneg _)) (mem_univ j)
  have heq : w j * (f ((k:ℝ) • x))^2 = (k:ℝ)^2*d := by simp [map_smul,d]; ring
  rw [heq] at hsingle
  have hm : (k:ℝ)*d ≤ (k:ℝ)^2*d :=
    mul_le_mul_of_nonneg_right (by nlinarith) hd.le
  exact (not_lt_of_ge (hsingle.trans ht)) (hkC.trans_le hm)

theorem actual_source_population_variance_impossible {Ω : Type} [Fintype Ω]
    (s : Ω → Assign (Fin 2)) (w : Ω → ℝ) (hw : law w) :
    ¬ ∃ C : ℝ, ∀ x, populationVariance x ≤ 1 →
      (∑ j, w j*(htEstimate unequalProp (s j) x-ate x)^2) ≤ C := by
  rintro ⟨C,hC⟩
  have hpos : ∃ j, 0 < w j := by
    by_contra! h
    have hz : ∀ j, w j = 0 := fun j => le_antisymm (h j) (hw.1 j)
    have hsum := hw.2
    simp [hz] at hsum
  obtain ⟨j,hj⟩ := hpos
  have h1 := populationVariance_unbounded_direction unequalProp s w hw C hC j hj 1 0
  change (∑ i, ((indicator (s j) i / unequalProp i - 1)*1 +
      (1-(1-indicator (s j) i)/(1-unequalProp i))*0)) / _ = 0 at h1
  have hn : (Fintype.card (Fin 2):ℝ) ≠ 0 := by norm_num
  have hz := (div_eq_zero_iff.mp h1).resolve_right hn
  simp only [mul_one,mul_zero,add_zero,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hz
  rw [Fin.sum_univ_two] at hz
  cases h0 : s j 0 <;> cases h1 : s j 1 <;> norm_num [indicator,unequalProp,h0,h1] at hz <;> exact (by norm_num : (2 : ℝ) ≠ 0) hz

#print axioms populationVariance_unbounded_direction
#print axioms actual_source_population_variance_impossible
end
end GSWSeminorm
