import GSWSeminormRisk
import Mathlib.Analysis.Convex.Combination
namespace GSWSeminorm
noncomputable section
open Finset
variable {ι : Type} [Fintype ι]

abbrev Outcome (ι : Type) := (ι → ℝ) × (ι → ℝ)
abbrev Assign (ι : Type) := ι → Bool

def indicator (s : Assign ι) : ι → ℝ := fun i => if s i then 1 else 0

def htEstimate (π : ι → ℝ) (s : Assign ι) (x : Outcome ι) : ℝ :=
  (∑ i, (indicator s i * x.1 i / π i -
      (1-indicator s i)*x.2 i/(1-π i))) / Fintype.card ι

def ate (x : Outcome ι) : ℝ := (∑ i, (x.1 i-x.2 i)) / Fintype.card ι

def htError (π : ι → ℝ) (s : Assign ι) : Outcome ι →ₗ[ℝ] ℝ where
  toFun x := (∑ i, ((indicator s i / π i - 1)*x.1 i +
     (1-(1-indicator s i)/(1-π i))*x.2 i)) / Fintype.card ι
  map_add' x y := by
    change (∑ i, ((indicator s i / π i - 1)*(x.1 i+y.1 i) +
      (1-(1-indicator s i)/(1-π i))*(x.2 i+y.2 i))) / _ =
      (∑ i, ((indicator s i / π i - 1)*x.1 i +
      (1-(1-indicator s i)/(1-π i))*x.2 i)) / _ +
      (∑ i, ((indicator s i / π i - 1)*y.1 i +
      (1-(1-indicator s i)/(1-π i))*y.2 i)) / _
    rw [← add_div, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  map_smul' a x := by
    change (∑ i, ((indicator s i / π i - 1)*(a*x.1 i) +
     (1-(1-indicator s i)/(1-π i))*(a*x.2 i))) / _ = a * ((∑ i, ((indicator s i / π i - 1)*x.1 i +
     (1-(1-indicator s i)/(1-π i))*x.2 i)) / _)
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

theorem htError_eq (π : ι → ℝ) (s : Assign ι) (x : Outcome ι) :
    htError π s x = htEstimate π s x - ate x := by
  change (∑ i, ((indicator s i / π i - 1)*x.1 i +
    (1-(1-indicator s i)/(1-π i))*x.2 i)) / _ = _
  unfold htEstimate ate
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

variable {Ω : Type} [Fintype Ω]

def law (w : Ω → ℝ) : Prop :=
  (∀ s, 0 ≤ w s) ∧ ∑ s, w s = 1

def marginals (π : ι → ℝ) (s : Ω → Assign ι) (w : Ω → ℝ) : Prop :=
  ∑ j, w j • indicator (s j) = π

def annihilating (p : Seminorm ℝ (Outcome ι)) (π : ι → ℝ) (s : Assign ι) : Prop :=
  ∀ x, p x = 0 → htError π s x = 0

theorem actual_finite_HT_iff (p : Seminorm ℝ (Outcome ι)) (π : ι → ℝ)
    (s : Ω → Assign ι) (w : Ω → ℝ) (hw : law w) :
    (∃ C : ℝ, ∀ x, p x ≤ 1 →
      (∑ j, w j*(htEstimate π (s j) x-ate x)^2) ≤ C) ↔
    ∀ j, 0 < w j → annihilating p π (s j) := by
  simp only [← htError_eq]
  exact finiteRisk_iff p hw.1 (fun j => htError π (s j))

def admissibleIndicators (p : Seminorm ℝ (Outcome ι)) (π : ι → ℝ) : Set (ι → ℝ) :=
  {v | ∃ s : Assign ι, annihilating p π s ∧ v = indicator s}

theorem actual_feasibility_iff (p : Seminorm ℝ (Outcome ι)) (π : ι → ℝ) :
    (∃ (Ω : Type) (_ : Fintype Ω) (s : Ω → Assign ι) (w : Ω → ℝ),
        law w ∧ marginals π s w ∧
        (∃ C : ℝ, ∀ x, p x ≤ 1 →
            (∑ j, w j*(htEstimate π (s j) x-ate x)^2) ≤ C)) ↔
    π ∈ convexHull ℝ (admissibleIndicators p π) := by
  classical
  constructor
  · rintro ⟨Ω,_,s,w,hw,hm,hr⟩
    have ha := (actual_finite_HT_iff p π s w hw).mp hr
    let t := univ.filter (fun j : Ω => 0 < w j)
    have hsum : ∑ j ∈ t, w j = 1 := by
      rw [← hw.2]
      apply sum_subset (filter_subset _ _)
      intro j _ hj
      have hn : ¬ 0 < w j := by simpa [t] using hj
      exact le_antisymm (le_of_not_gt hn) (hw.1 j)
    have hmean : ∑ j ∈ t, w j • indicator (s j) = π := by
      rw [← hm]
      apply sum_subset (filter_subset _ _)
      intro j _ hj
      have hn : ¬ 0 < w j := by simpa [t] using hj
      rw [le_antisymm (le_of_not_gt hn) (hw.1 j),zero_smul]
    refine mem_convexHull_of_exists_fintype (fun j : t => w j) (fun j : t => indicator (s j))
        (fun j => hw.1 j) ?_ ?_ ?_
    · rw [← hsum, ← sum_attach t]; rfl
    · intro j
      exact ⟨s j,ha j (mem_filter.mp j.property).2,rfl⟩
    · rw [← hmean, ← sum_attach t]; rfl
  · intro h
    obtain ⟨Ω,_,w,v,hw,hs,hv,hm⟩ := mem_convexHull_iff_exists_fintype.mp h
    choose s ha hs' using hv
    have hLaw : law w := ⟨hw,hs⟩
    refine ⟨Ω,inferInstance,s,w,hLaw,?_,(actual_finite_HT_iff p π s w hLaw).mpr (fun j _ => ha j)⟩
    unfold marginals
    simpa only [← hs'] using hm

#print axioms htError_eq
#print axioms actual_finite_HT_iff
#print axioms actual_feasibility_iff
end
end GSWSeminorm
