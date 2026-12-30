import GSWSeminormTradeoff
import GSWSeminormPartition
namespace GSWSeminorm
noncomputable section
open Finset Set
variable {ι : Type} [Fintype ι]

def constantOut (a b : ℝ) : Outcome ι := (fun _ => a,fun _ => b)
def mean (a : ι → ℝ) : ℝ := (∑ i, a i) / Fintype.card ι

def populationVariance (x : Outcome ι) : ℝ :=
  (∑ i, ((x.1 i-mean x.1)^2+(x.2 i-mean x.2)^2)) / Fintype.card ι

theorem variance_zero_iff [Nonempty ι] (x : Outcome ι) :
    populationVariance x = 0 ↔ ∃ a b : ℝ, x = constantOut a b := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro h
    unfold populationVariance at h
    have hz := (div_eq_zero_iff.mp h).resolve_right hn
    have hterm (i : ι) : (x.1 i-mean x.1)^2+(x.2 i-mean x.2)^2 = 0 := by
      have hle := single_le_sum (s := univ)
        (f := fun i => (x.1 i-mean x.1)^2+(x.2 i-mean x.2)^2)
        (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ i)
      rw [hz] at hle
      exact le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _))
    refine ⟨mean x.1,mean x.2,?_⟩
    apply Prod.ext <;> funext i
    · change x.1 i = mean x.1
      nlinarith [hterm i,sq_nonneg (x.2 i-mean x.2)]
    · change x.2 i = mean x.2
      nlinarith [hterm i,sq_nonneg (x.1 i-mean x.1)]
  · rintro ⟨a,b,rfl⟩
    have ha : mean (fun _ : ι => a) = a := by simp [mean,hn]
    have hb : mean (fun _ : ι => b) = b := by simp [mean,hn]
    simp [populationVariance,constantOut,ha,hb]

def nullConstants (p : Seminorm ℝ (Outcome ι)) : Prop :=
  ∀ x, p x = 0 ↔ ∃ a b : ℝ, x = constantOut a b

theorem population_atom_iff [Nonempty ι] (p : Seminorm ℝ (Outcome ι)) (hp : nullConstants p)
    (π : ι → ℝ) (s : Assign ι) :
    annihilating p π s ↔
      (∑ i, indicator s i/π i) = Fintype.card ι ∧
      (∑ i, (1-indicator s i)/(1-π i)) = Fintype.card ι := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro h
    have h1 := h (constantOut 1 0) ((hp _).mpr ⟨1,0,rfl⟩)
    have h2 := h (constantOut 0 1) ((hp _).mpr ⟨0,1,rfl⟩)
    change (∑ i, ((indicator s i / π i - 1)*1 +
      (1-(1-indicator s i)/(1-π i))*0)) / _ = 0 at h1
    change (∑ i, ((indicator s i / π i - 1)*0 +
      (1-(1-indicator s i)/(1-π i))*1)) / _ = 0 at h2
    have hz1 := (div_eq_zero_iff.mp h1).resolve_right hn
    have hz2 := (div_eq_zero_iff.mp h2).resolve_right hn
    simp [sum_sub_distrib] at hz1 hz2
    exact ⟨sub_eq_zero.mp hz1,(sub_eq_zero.mp hz2).symm⟩
  · rintro ⟨ha,hb⟩ x hx
    obtain ⟨a,b,rfl⟩ := (hp x).mp hx
    change (∑ i, ((indicator s i / π i - 1)*a +
      (1-(1-indicator s i)/(1-π i))*b)) / _ = 0
    rw [sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib,sum_sub_distrib,ha,hb]
    simp

def unequalProp : Fin 2 → ℝ := ![1/4,3/4]

theorem no_unequal_atom (p : Seminorm ℝ (Outcome (Fin 2))) (hp : nullConstants p)
    (s : Assign (Fin 2)) : ¬ annihilating p unequalProp s := by
  intro hs
  obtain ⟨h,_⟩ := (population_atom_iff p hp unequalProp s).mp hs
  rw [Fin.sum_univ_two] at h
  cases h0 : s 0 <;> cases h1 : s 1 <;> norm_num [indicator,unequalProp,h0,h1] at h

theorem no_unequal_robust_design (p : Seminorm ℝ (Outcome (Fin 2))) (hp : nullConstants p) :
    ¬ (∃ (Ω : Type) (_ : Fintype Ω) (s : Ω → Assign (Fin 2)) (w : Ω → ℝ),
        law w ∧ marginals unequalProp s w ∧
        (∃ C : ℝ, ∀ x, p x ≤ 1 →
            (∑ j, w j*(htEstimate unequalProp (s j) x-ate x)^2) ≤ C)) := by
  rw [actual_feasibility_iff]
  have he : admissibleIndicators p unequalProp = ∅ := by
    ext v
    constructor
    · rintro ⟨s,hs,_⟩
      exact (no_unequal_atom p hp s hs).elim
    · simp
  rw [he,convexHull_empty]
  simp

#print axioms variance_zero_iff
#print axioms population_atom_iff
#print axioms no_unequal_robust_design
end
end GSWSeminorm
