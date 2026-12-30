import RecoverySize

/-! Joint result for greedy compilation, evaluation, backtracking and
the returned optimal assignment. Work counts table entries at leaves,
candidate pairs and merge tests, including recomputed subtrees. -/
namespace Gilbert.ExecutableBounds
open Gilbert.RecoveryWork Gilbert.Rebuild Gilbert.TableBounds Gilbert.TreeSolver
open Gilbert.RepairOutput Gilbert.IntegerDP Gilbert.IntegerBands Gilbert.TaggedNet
open Gilbert.OptimalBudget Gilbert.GreedyWidth Gilbert.BagDecision Gilbert.DPWork
open Finset SimpleGraph

variable {V : Type*} [LinearOrder V]

lemma lower_size {B : ℕ} {i : Bin} (a : Gilbert.EndpointSize.Small B (band i)) :
    i.lo.toNat ≤ B := by
  have h := (Gilbert.RecoverySize.size a).1
  omega

lemma result {D : Finset (Sym2 V)} {w : Sym2 V → ℕ} {B : ℕ}
    (hw : ∀ e ∈ D, 1 ≤ w e) (hi : ∀ e ∈ D, w e ≤ B)
    (t : TaggedNet.Tree V) (io : Bool) :
    ∀ e ∈ D, (recover t D w io).2 e ≤ 1+leaves t*B+leaves t*(leaves t*B) := by
  intro e m
  let M := D.card+1
  let T := tab D w io M t
  let c := minimum D.card (accepts T)
  have low : c < M := by
    dsimp only [c,M,minimum]
    split
    · rename_i h
      exact mem_range.mp (mem_filter.mp (min'_mem _ h)).1
    · omega
  have defn : recover t D w io =
      match read T c with
      | [] => (c,w)
      | a::_ => (c,rebuild D w io M t c a.lo) := by rfl
  rw [defn]
  cases eq : read T c with
  | nil =>
    have u := Nat.le_mul_of_pos_left B (positive t)
    exact (hi e m).trans (by omega)
  | cons i tail =>
    have k : i ∈ read T c := by simp [eq]
    have y := lower_size (endpoints D w hi io M t c low i k)
    have a := (implements D w hw io M t c low).1
    have p : Contains (read T c) i.lo :=
      ⟨i,k,Gilbert.MergeIntervals.left_mem (a.1 _ k)⟩
    exact (Gilbert.RecoverySize.all hw hi t le_rfl c low _ i.pos p e).trans
      (Nat.add_le_add_right (Nat.add_le_add_left y 1) _)

theorem solve [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {B : ℕ}
    (tw : WidthAtMostTwo G) (sz : 2 ≤ Fintype.card V) (w : Sym2 V → ℕ)
    (hw : ∀ e ∈ G.edgeFinset, 1 ≤ w e) (hi : ∀ e ∈ G.edgeFinset, w e ≤ B) (io : Bool) :
    let n := 2*(Fintype.card V-2)+1
    let M := G.edgeFinset.card+1
    ∃ p k r, compile (Fintype.card V-2) univ G.edgeFinset = some p ∧
      leaves p = n ∧ repair univ G.edgeFinset w io = some (k,r) ∧
      Output G w io k r ∧ (∀ e ∈ G.edgeFinset, r e ≤ 1+n*B+n*(n*B)) ∧
      cost G.edgeFinset w io M p + rebuildCost G.edgeFinset w io M p ≤
        n*(M+cap M (n*M)) + n^2 * unit M (n*M) := by
  let M := G.edgeFinset.card+1
  obtain ⟨p,u,v,h,t,sub,length⟩ := compiled (Fintype.card V-2) univ G.edgeFinset tw
    (by rw [card_univ]; omega)
  obtain ⟨_,_,_,_,b⟩ := TaggedProof.realizes t G.edgeFinset w
  have c := b M io (leaves p) le_rfl
  have recCost := overhead hw p c
  have build := total _ w hw io p M _ c
  have out := result hw hi p io
  rw [length] at recCost build out
  refine ⟨p,_,_,h,length,?_,recover_ok t sub hw io,out,?_⟩
  · simp [repair,card_univ,not_lt.mpr sz,h]
  · exact Nat.add_le_add ((Nat.le_add_right _ _).trans build) recCost

end Gilbert.ExecutableBounds
#print axioms Gilbert.ExecutableBounds.solve
