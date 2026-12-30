import GSWSeminormHT
import Mathlib.Analysis.Convex.Topology
namespace GSWSeminorm
noncomputable section
open Finset Set
variable {Ω J : Type} [Fintype Ω]

def score (a w : Ω → ℝ) : ℝ := ∑ s, w s*a s
def weightSet (a : J → Ω → ℝ) (b : J → ℝ) : Set (Ω → ℝ) :=
  {w | law w ∧ ∀ j, score (a j) w ≤ b j}

theorem continuous_score (a : Ω → ℝ) : Continuous (score a) := by
  unfold score
  fun_prop

theorem score_mix (a v w : Ω → ℝ) (l r : ℝ) :
    score a (l • v+r • w) = l*score a v+r*score a w := by
  unfold score
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change (l*v i+r*w i)*a i = _
  ring

theorem compact_weights (a : J → Ω → ℝ) (b : J → ℝ) :
    IsCompact (weightSet a b) := by
  have hclosed : IsClosed (weightSet a b) := by
    have hEq :
        weightSet a b =
        ((⋂ s : Ω, {w : Ω → ℝ | 0 ≤ w s}) ∩
         {w | score (fun _ => 1) w = 1}) ∩
        (⋂ j : J, {w | score (a j) w ≤ b j}) := by
      ext w
      simp [weightSet, law, score]
    rw [hEq]
    exact ((isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)).inter
      (isClosed_eq (continuous_score _) continuous_const)).inter
      (isClosed_iInter fun j => isClosed_le (continuous_score _) continuous_const)
  refine (isCompact_Icc (a := (0 : Ω → ℝ)) (b := (1 : Ω → ℝ))).of_isClosed_subset hclosed ?_
  intro w hw
  have hw' := hw.1
  constructor
  · exact hw'.1
  · intro s
    change w s ≤ 1
    rw [← hw'.2]
    exact single_le_sum (fun t _ => hw'.1 t) (mem_univ s)

theorem convex_weights (a : J → Ω → ℝ) (b : J → ℝ) :
    Convex ℝ (weightSet a b) := by
  intro v hv w hw l r hl hr hlr
  refine ⟨⟨fun s => add_nonneg (mul_nonneg hl (hv.1.1 s)) (mul_nonneg hr (hw.1.1 s)),?_⟩,?_⟩
  · change (∑ s, (l*v s+r*w s)) = 1
    rw [sum_add_distrib,← mul_sum,← mul_sum,hv.1.2,hw.1.2,mul_one,mul_one,hlr]
  · intro j
    rw [score_mix]
    calc
      l*score (a j) v + r*score (a j) w ≤ l*b j+r*b j :=
        add_le_add (mul_le_mul_of_nonneg_left (hv.2 j) hl) (mul_le_mul_of_nonneg_left (hw.2 j) hr)
      _ = b j := by rw [← add_mul,hlr,one_mul]

theorem attained_linear_optimum (a : J → Ω → ℝ) (b : J → ℝ)
    (c : Ω → ℝ) (hne : (weightSet a b).Nonempty) :
    ∃ w ∈ weightSet a b, ∀ v ∈ weightSet a b, score c w ≤ score c v := by
  obtain ⟨w,hw,hmin⟩ := (compact_weights a b).exists_isMinOn hne (continuous_score c).continuousOn
  exact ⟨w,hw,fun v hv => hmin hv⟩

#print axioms compact_weights
#print axioms convex_weights
#print axioms attained_linear_optimum
end
end GSWSeminorm
