import RailWidth
import RailLower
import RailUpper

/-! Direct reduction from the positive, even-total partition problem.
Both outputs have positive integer inputs on the same simple graph. -/
namespace Gilbert.RailReduction
open Finset Gilbert.RailGraph Gilbert.RailBags Gilbert.RailWidth
open scoped Classical
variable {n T : ℕ} {x : ℕ → ℕ}

def Partition (n T : ℕ) (x : ℕ → ℕ) :=
  ∃ S ⊆ range (n+1), ∑ i ∈ S, x i = T

lemma formulation (sum : ∑ i ∈ range (n+1), x i = 2*T) :
    Partition n T x ↔ Split n T x := by
  constructor
  · rintro ⟨S,m,h⟩
    let f : ℕ → Bool := fun i => decide (i ∈ S)
    have k : part x f true (n+1) = T := by
      unfold part
      rw [← sum_filter,show (range (n+1)).filter (fun i => f i = true) = S by
        ext i; simp only [mem_filter,f,decide_eq_true_eq]; exact and_iff_right_of_imp (fun a => m a)]
      exact h
    have e := total x f (n+1)
    refine ⟨f,fun b => ?_⟩
    cases b <;> omega
  · rintro ⟨f,h⟩
    exact ⟨_,filter_subset (fun i => f i = true) (range (n+1)),by rw [sum_filter]; exact h true⟩

lemma integer (hT : 1 ≤ T) (sum : ∑ i ∈ range (n+1), x i = 2*T)
    (u v : V n) (e : Arc u v) :
    ∃ w : ℕ, 1 ≤ w ∧ w ≤ 4*T+6*n+8 ∧ wt T x s(u,v) = (w:ℝ) := by
  rw [read e]
  have bound (i : Idx n) : x i ≤ 2*T := by
    rw [← sum]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr i.isLt)
  cases e with
  | long => exact ⟨4*T+6*n+8,by omega,le_rfl,by simp only [RailGraph.val,W]; push_cast; ring⟩
  | entry b | exit b => exact ⟨T+3,by omega,by omega,by simp [RailGraph.val]⟩
  | first i => exact ⟨2*T+6,by omega,by omega,by simp [RailGraph.val]⟩
  | second i => exact ⟨2*T,by omega,by omega,by simp [RailGraph.val]⟩
  | short i b => exact ⟨2,by omega,by omega,by simp [RailGraph.val]⟩
  | left i b | right i b =>
    exact ⟨x i+1,by omega,by have := bound i; omega,by simp [RailGraph.val]⟩
  | gap i j b h =>
    have ne : j ≠ i := by intro z; subst j; omega
    exact ⟨4,by omega,by omega,by simp [RailGraph.val,ne]⟩

theorem reduction (hT : 1 ≤ T) (hx : ∀ i < n+1, 1 ≤ x i)
    (sum : ∑ i ∈ range (n+1), x i = 2*T) :
    TreeCertificate (graph n) (spine n) leaf parent ∧
    PathCertificate (graph n) (path n) ∧
    (∀ e ∈ (graph n).edgeSet, ∃ w : ℕ, 1 ≤ w ∧ w ≤ 4*T+6*n+8 ∧ wt T x e = (w:ℝ)) ∧
    ∀ io, Gilbert.GraphDecision.Repair (graph n) (wt T x) (n+1) io ↔ Partition n T x := by
  refine ⟨tree n,chain n,?_,?_⟩
  · intro e
    induction e using Sym2.ind with
    | _ u v =>
      intro g
      change Arc u v ∨ Arc v u at g
      rcases g with a|a
      · exact integer hT sum _ _ a
      · rw [Sym2.eq_swap]
        exact integer hT sum _ _ a
  · intro io
    rw [bridge,formulation sum]
    exact ⟨RailLower.necessity sum,RailUpper.sufficiency hT hx io⟩

end Gilbert.RailReduction
#print axioms Gilbert.RailReduction.reduction
