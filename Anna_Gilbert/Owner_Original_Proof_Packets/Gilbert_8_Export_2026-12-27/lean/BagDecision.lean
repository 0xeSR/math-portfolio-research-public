import WidthDecision
import BagOrder

/-! Main Q3 decision theorem with ordinary bag hypotheses, including
disconnected graphs. The degenerate case needs no table. -/
namespace Gilbert.BagDecision
open Gilbert.BagOrder Gilbert.Network Gilbert.TableWork Gilbert.GraphDecision
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ℝ}

def WidthAtMostTwo (G : SimpleGraph V) [DecidableRel G.Adj] :=
  ∃ L, Ordered L ∧ vertices L = univ ∧ G.edgeFinset ⊆ edges L

theorem root_test (tw : WidthAtMostTwo G) (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) (io : Bool) :
    let M := G.edgeFinset.card + 1
    (G.edgeFinset = ∅ ∧ ∀ c, Repair G w c io) ∨
    ∃ n f F r b, n + 3 = 2*Fintype.card V ∧ Built M n f F ∧ Count M n F r b ∧
      F.card ≤ n*M ∧ r ≤ n^2*M ∧ 2*b ≤ n*(n-1)*M^2 ∧
      ∀ c < M, (Repair G w c io ↔ ∃ t, (c,t) ∈ F) := by
  obtain ⟨L,order,allV,allE⟩ := tw
  have h := eliminate order
  rw [allV] at h
  rcases h with ⟨_,empty⟩|e
  · have z : G.edgeFinset = ∅ := subset_empty.mp (empty ▸ allE)
    left
    refine ⟨z,?_⟩
    intro c
    refine ⟨w,fun a ha => one_pos.trans_le (hw a ha),?_,fun _ _ _ => le_rfl,by simp⟩
    intro x y e
    have m : s(x,y) ∈ G.edgeFinset := mem_edgeFinset.mpr e
    simp [z] at m
  · exact Or.inr (WidthDecision.decision (weaken e allE) hw io)

end Gilbert.BagDecision
#print axioms Gilbert.BagDecision.root_test
