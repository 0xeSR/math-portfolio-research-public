import CliqueBits
import DemandBits
namespace Gilbert.BitResults
open Gilbert.BitTape Gilbert.CliqueBits Gilbert.CliqueTransfer Gilbert.GreedyWidth
open Gilbert.OrdinaryClique Gilbert.DemandGraph Finset SimpleGraph Real Filter

def prepare {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    Bool ⊕ List ℕ :=
  if hk : 2 ≤ k then
    match pick univ G.Adj with
    | none => .inl false
    | some p => .inr (CliqueBits.records G p.1 p.2 hk)
  else .inl (decide (k ≤ n))

def answer (M : Machine) (z : Bool) (B : ℕ) : Bool ⊕ List ℕ → Prop
  | .inl b => z = b
  | .inr ns => ∃ t, Runs M (pack ns) [z] t ∧ (pack ns).length+t ≤ B

theorem clique {M : Machine} {io : Bool} {f : ℕ → ℕ} {d : ℕ}
    (ok : CliqueBits.Accepts M io f d) :
    ∃ e : ℕ, ∃ g : ℕ → ℕ, ∀ (k n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ∃ z, answer M z (g k * (n+1)^e) (prepare G k) ∧ (z = true ↔ ¬ G.CliqueFree k) := by
  obtain ⟨e,g,u⟩ := work_bound f d
  refine ⟨e,g,?_⟩
  intro k n G _
  unfold prepare
  split
  · rename_i hk
    by_cases h : ∃ a b, G.Adj a b
    · obtain ⟨a,b,ab⟩ := h
      obtain ⟨x,_,y,_,v,l⟩ := picked (S:=univ) (P:=G.Adj)
        ⟨a,mem_univ _,b,mem_univ _,ab⟩
      rw [l]
      obtain ⟨_,_,z,t,r,s,c⟩ := CliqueBits.query G x y v hk ok
      exact ⟨z,⟨t,r,c.trans (u k n)⟩,s⟩
    · push_neg at h
      have l : pick univ G.Adj = none := by simp [pick,first,h]
      rw [l]
      exact ⟨false,rfl,by simp [edgeless G h hk]⟩
  · rename_i hk
    have t : (k ≤ n ↔ ¬ G.CliqueFree k) := by
      rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
      · simp
      · rw [cliqueFree_one]
        cases n <;> simp
        infer_instance
    exact ⟨decide (k ≤ n),rfl,by simpa using t⟩

theorem cut {M : Machine} {io : Bool} {C : ℝ} {q b d : ℕ} (hc : 0 ≤ C)
    (ok : DemandBits.Accepts M io C q b d) {a : ℝ} (p : 0 < a) :
    ∃ n₀, ∀ (D : Data) [DecidableRel D.base.Adj], n₀ ≤ D.n →
      Function.Injective (fun i => (D.s i,D.t i)) →
      let xs := pack (DemandBits.records D)
      ∃ ys t, Runs M xs ys t ∧
        xs.length+t ≤ DemandBits.limit D.n + b*(DemandBits.limit D.n+1)^d ∧
        Multicut D (DemandBits.project D ys) ∧
        ∀ F, Multicut D F →
          ((DemandBits.project D ys).card:ℝ) ≤ exp (a * √(log D.n))*F.card := by
  obtain ⟨n,h⟩ := eventually_atTop.1 (DemandThreshold.dominates (C*5^q) q p)
  refine ⟨max 2 n,?_⟩
  intro D _ hn u
  obtain ⟨j,k⟩ := max_le_iff.mp hn
  obtain ⟨ys,t,r,z,g,v⟩ := DemandBits.transfer D j u hc ok
  exact ⟨ys,t,r,z,g,fun F w => (v F w).trans
    (mul_le_mul_of_nonneg_right (h _ k).le (by positivity))⟩

end Gilbert.BitResults
#print axioms Gilbert.BitResults.clique
#print axioms Gilbert.BitResults.cut
