import TaggedProof
import OptimalBudget
/-! Bare graph input and executable minimum repair budget. -/
namespace Gilbert.TreeSolver
open Gilbert.GraphDecision Gilbert.BagDecision Gilbert.GreedyWidth Gilbert.TaggedNet
open Gilbert.IntegerDP Gilbert.IntegerBands Gilbert.OptimalBudget Finset SimpleGraph

variable {V : Type*} [LinearOrder V]

def accepts (T : Table) (c : ℕ) := !(read T c).isEmpty

def solve (S : Finset V) (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) (io : Bool) : Option ℕ :=
  if S.card < 2 then some 0 else
    match compile (S.card-2) S D with
    | none => none
    | some tree => some (minimum D.card (accepts (tab D w io (D.card+1) tree)))

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ℕ} {t : TaggedNet.Tree V} {u v : V}

lemma test (h : TaggedNet.Valid t univ u v) (sub : G.edgeFinset ⊆ keys t)
    (hw : ∀ e ∈ G.edgeFinset, 1 ≤ w e) (io : Bool) (c : ℕ) (l : c ≤ G.edgeFinset.card) :
    accepts (tab G.edgeFinset w io (G.edgeFinset.card+1) t) c = true ↔
      Repair G (fun e => (w e : ℝ)) c io := by
  obtain ⟨E,a,ex,_⟩ := TaggedProof.realizes h G.edgeFinset w
  have input : Input G (fun e => (w e : ℝ)) E :=
    ⟨a.support.trans (inter_eq_left.mpr sub),a.once,a.wt⟩
  have pos : ∀ e ∈ G.edgeSet, (1:ℝ) ≤ w e :=
    fun e m => by exact_mod_cast hw e (mem_edgeFinset.mpr m)
  rw [Disconnected.bridge input pos u v]
  obtain ⟨r,s⟩ := implements _ _ hw io (G.edgeFinset.card+1) t c (Nat.lt_succ_of_le l)
  unfold accepts
  rw [Bool.not_eq_true',List.isEmpty_eq_false_iff]
  constructor
  · intro k
    obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ k
    exact ⟨_,(ex io c _).mp ((s _).mp ⟨i,m,MergeIntervals.left_mem (r.1 i m)⟩)⟩
  · rintro ⟨x,k⟩
    obtain ⟨i,m,_⟩ := (s x).mpr ((ex io c x).mpr k)
    exact List.ne_nil_of_mem m

theorem correct (tw : WidthAtMostTwo G) (hw : ∀ e ∈ G.edgeFinset, 1 ≤ w e) (io : Bool) :
    ∃ k, solve univ G.edgeFinset w io = some k ∧
      ∀ c, k ≤ c ↔ Repair G (fun e => (w e : ℝ)) c io := by
  unfold solve
  by_cases low : (univ : Finset V).card < 2
  · rw [if_pos low]
    have no : G.edgeFinset = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have a : G.Adj x y := mem_edgeFinset.mp he
        have z := card_le_card (subset_univ ({x,y} : Finset V))
        rw [card_pair a.ne] at z
        omega
    refine ⟨0,rfl,?_⟩
    intro c
    exact iff_of_true (Nat.zero_le _) (OptimalBudget.monotone (full G _ io) (by simp [no]))
  · rw [if_neg low]
    obtain ⟨p,x,y,k,t,sub,_⟩ := compiled ((univ : Finset V).card-2) univ G.edgeFinset tw (by omega)
    rw [k]
    exact ⟨_,rfl,optimal (accepts (tab G.edgeFinset w io (G.edgeFinset.card+1) p)) (test t sub hw io)⟩

end Gilbert.TreeSolver
#print axioms Gilbert.TreeSolver.correct
