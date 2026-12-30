import FatTriangles
import Q5Reduction

/-! Additional consequences for Q1, Q5 and Q6. -/
namespace Gilbert.Applications
open Finset Filter Topology

/-- The bivalued criterion, counting the heavy and light edges on a
simple cycle. The expression on the left compares twice the maximum edge
with the total length. -/
theorem two_weights (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (l h : ℕ) (length : 3 ≤ l+h) :
    (2 * (if h = 0 then a else b) > l*a + h*b) ↔
      h = 1 ∧ (l : ℝ)*a < b := by
  by_cases z : h = 0
  · subst h
    have hl : (3:ℝ) ≤ l := by exact_mod_cast (by omega : 3 ≤ l)
    simp only [if_true,Nat.cast_zero,zero_mul,add_zero]
    constructor
    · intro k
      nlinarith
    · rintro ⟨bad,_⟩
      contradiction
  rw [if_neg z]
  by_cases one : h=1
  · subst h
    simp only [Nat.cast_one,one_mul,true_and]
    constructor <;> intro <;> linarith
  · have hh : (2:ℝ) ≤ h := by exact_mod_cast (by omega : 2 ≤ h)
    have hl : 0 ≤ (l : ℝ)*a := by positivity
    constructor
    · intro k
      nlinarith
    · exact fun w => (one w.1).elim

/-- No cycle of a simple graph is broken at ratio at most two. -/
theorem low_ratio (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (small : b ≤ 2*a)
    (l h : ℕ) (size : 3 ≤ l+h) :
    2 * (if h = 0 then a else b) ≤ l*a + h*b := by
  by_contra! bad
  obtain ⟨e,k⟩ := (two_weights a b ha hab l h size).mp bad
  have hl : (2:ℝ) ≤ l := by exact_mod_cast (by omega : 2 ≤ l)
  nlinarith

/-- Q5. Equality of the decision problems at *every* budget for the
private-copy set system. -/
theorem cut_iff_hit {α ι : Type*} [DecidableEq α] [DecidableEq ι] {M : ℕ}
    (paths : ι → Finset (Finset α)) (A : Finset α) (k : ℕ)
    (sub : ∀ i, ∀ P ∈ paths i, P ⊆ A) (ne : ∀ i, ∀ P ∈ paths i, P.Nonempty)
    (copies : A.card < M) :
    (∃ S, Q5.IsHit M paths S ∧ S.card ≤ k) ↔
    (∃ F, Q5.IsMulticut paths F ∧ F.card ≤ k) := by
  constructor
  · rintro ⟨S,hS,le⟩
    obtain ⟨F,cut,sz⟩ := Q5.multicut_of_hit paths A sub ne copies S hS
    exact ⟨F,cut,sz.trans le⟩
  · rintro ⟨F,cut,le⟩
    obtain ⟨hit,sz⟩ := Q5.hit_of_multicut (M:=M) paths F cut
    exact ⟨_,hit,sz.le.trans le⟩

/-- Q5, literal deficit version. At stage j the last entrance beats
the stage-two edges, all earlier entrances, all diamonds and pendants. -/
theorem greedy_loads (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
    2 * (2^j - 1) < 2 * 2^j ∧
    (i < j → 2 * 2^i < 2 * 2^j) ∧
    2 * 2^(i-1) < 2 * 2^j ∧ 2^(j+1) - 2 < 2 * 2^j := by
  have p : 0 < (2:ℕ)^j := by positivity
  have mono : ∀ k : ℕ, k < j → (2:ℕ)^k < 2^j :=
    fun k h => pow_lt_pow_right₀ (by decide) h
  have d := mono (i-1) (by omega)
  rw [pow_succ]
  refine ⟨by omega, fun h => ?_, by omega, by omega⟩
  have := mono i h
  omega

/-- Converting a thin fraction to an expectation lower bound on a finite
sample space. -/
theorem mean_lower {I : Type*} [Fintype I] [Nonempty I] (X : I → ℝ)
    (nonneg : ∀ i, 0 ≤ X i) (s : ℝ) (hs : 0 ≤ s) (thin : Finset I)
    (outside : ∀ i, i ∉ thin → s ≤ X i) (p : ℝ)
    (prob : (thin.card : ℝ) / Fintype.card I ≤ p) :
    s * (1-p) ≤ (∑ i, X i) / Fintype.card I := by
  classical
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ i : I, s ≤ ∑ i : I, (X i + if i ∈ thin then s else 0) := by
    apply sum_le_sum
    intro i _
    by_cases h : i ∈ thin
    · rw [if_pos h]
      linarith [nonneg i]
    · simpa [h] using outside i h
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter] at hsum
  simp only [sum_const,card_univ,nsmul_eq_mul] at hsum
  have bound := mul_le_mul_of_nonneg_right ((div_le_iff₀ hn).mp prob) hs
  rw [le_div_iff₀ hn]
  nlinarith

/-- The final deterministic sandwich after normalization in Q6.
The probabilistic graph estimates supplying the hypotheses are separate. -/
theorem slim_limit (s p d q X : ℕ → ℝ) (C : ℝ)
    (hs : Tendsto s atTop (𝓝 (1/2))) (hp : Tendsto p atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 1)) (hq : Tendsto q atTop (𝓝 0))
    (lower : ∀ᶠ n in atTop, s n * (1-p n) ≤ X n)
    (upper : ∀ᶠ n in atTop, X n ≤ d n / 2 + C*q n) :
    Tendsto X atTop (𝓝 (1/2)) := by
  have l : Tendsto (fun n => s n * (1-p n)) atTop (𝓝 (1/2)) := by
    simpa using hs.mul ((tendsto_const_nhds (x:=(1:ℝ))).sub hp)
  have u : Tendsto (fun n => d n / 2 + C*q n) atTop (𝓝 (1/2)) := by
    simpa using (hd.div_const 2).add (hq.const_mul C)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l u lower upper

end Gilbert.Applications
#print axioms Gilbert.Applications.low_ratio
#print axioms Gilbert.Applications.cut_iff_hit
#print axioms Gilbert.Applications.greedy_loads
#print axioms Gilbert.Applications.mean_lower
#print axioms Gilbert.Applications.slim_limit
