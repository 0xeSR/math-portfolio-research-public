import Rebuild
import TreeSolver
/-! A repair with positive integer lengths, optimal among arbitrary
positive real assignments. No decomposition or search bound is an input. -/
namespace Gilbert.RepairOutput
open Gilbert.Rebuild Gilbert.TreeSolver Gilbert.IntegerBands Gilbert.IntegerDP
open Gilbert.TaggedNet Gilbert.GraphDecision Gilbert.BagDecision Gilbert.GreedyWidth
open Gilbert.OptimalBudget SimpleGraph Finset
variable {V : Type*} [LinearOrder V]

def recover (t : TaggedNet.Tree V) (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) (io : Bool) :
    ℕ × (Sym2 V → ℕ) :=
  let table := tab D w io (D.card+1) t
  let k := minimum D.card (accepts table)
  match read table k with
  | [] => (k,w)
  | a::_ => (k,rebuild D w io (D.card+1) t k a.lo)

def repair (S : Finset V) (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) (io : Bool) :
    Option (ℕ × (Sym2 V → ℕ)) :=
  if S.card < 2 then some (0,w) else
    (compile (S.card-2) S D).map (fun t => recover t D w io)

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w r : Sym2 V → ℕ} {io : Bool} {t : TaggedNet.Tree V} {S : Finset V}
    {u v : V} {k : ℕ} {z : ℤ}

def Output (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) (io : Bool)
    (k : ℕ) (r : Sym2 V → ℕ) : Prop :=
  (∀ e ∈ G.edgeFinset, 1 ≤ r e ∧ (io = true → w e ≤ r e)) ∧
  Cut.Consistent G (fun e => (r e : ℝ)) ∧
  (G.edgeFinset.filter (fun e => r e ≠ w e)).card = k ∧
  ∀ c, k ≤ c ↔ Repair G (fun e => (w e : ℝ)) c io

omit [LinearOrder V] in
lemma zero_consistent (ok : Repair G (fun e => (r e : ℝ)) 0 false) :
    Cut.Consistent G (fun e => (r e : ℝ)) := by
  obtain ⟨l,_,c,_,h⟩ := ok
  have eq : ∀ e ∈ G.edgeSet, (r e:ℝ) = l e := by
    intro e m
    by_contra n
    have z := card_pos.mpr (show (G.edgeFinset.filter (fun e => l e ≠ (r e:ℝ))).Nonempty from
      ⟨e,mem_filter.mpr ⟨mem_edgeFinset.mpr m,Ne.symm n⟩⟩)
    exact (Nat.not_lt_of_ge h z).elim
  intro x y a p
  dsimp only
  rw [eq _ a,Disconnected.same_walk l (fun i => (r i:ℝ)) eq p]
  exact c _ _ a p

lemma from_edits (a : TaggedNet.Valid t univ u v) (sub : G.edgeFinset ⊆ keys t)
    (e : Edited G.edgeFinset w io t k z r)
    (opt : ∀ c, k ≤ c ↔ Repair G (fun e => (w e : ℝ)) c io) :
    Output G w io k r := by
  unfold Edited at e
  rw [inter_eq_left.mpr sub] at e
  obtain ⟨pos,le,h⟩ := e
  obtain ⟨E,b,ex,_⟩ := TaggedProof.realizes a G.edgeFinset r
  have inp : Input G (fun e => (r e:ℝ)) E :=
    ⟨b.support.trans (inter_eq_left.mpr sub),b.once,b.wt⟩
  have c := zero_consistent (r:=r) ((Disconnected.bridge inp
    (fun j m => by exact_mod_cast (pos j (mem_edgeFinset.mpr m)).1) u v false 0).mpr
    ⟨_,(ex false 0 _).mp h⟩)
  refine ⟨pos,c,le_antisymm le ((opt _).mpr ?_),opt⟩
  refine ⟨fun e => r e,?_,c,?_,?_⟩
  · intro j m
    dsimp only
    exact zero_lt_one.trans_le (by exact_mod_cast (pos j (mem_edgeFinset.mpr m)).1)
  · intro l j m
    dsimp only
    exact_mod_cast (pos j (mem_edgeFinset.mpr m)).2 l
  · simp

theorem recover_ok (h : TaggedNet.Valid t univ u v) (sub : G.edgeFinset ⊆ keys t)
    (hw : ∀ e ∈ G.edgeFinset, 1 ≤ w e) (io : Bool) :
    let a := recover t G.edgeFinset w io
    Output G w io a.1 a.2 := by
  let M := G.edgeFinset.card+1
  let T := tab G.edgeFinset w io M t
  let c := minimum G.edgeFinset.card (accepts T)
  have opt : ∀ b, c ≤ b ↔ Repair G (fun e => (w e:ℝ)) b io :=
    optimal _ (test h sub hw io)
  have le : c ≤ G.edgeFinset.card := (opt _).mpr (full G _ io)
  have non : accepts T c = true := (test h sub hw io c le).mpr ((opt _).mp le_rfl)
  have l : c < M := Nat.lt_succ_of_le le
  have v := (implements _ _ hw io M t c l).1
  have defn : recover t G.edgeFinset w io =
      match read T c with
      | [] => (c,w)
      | a::_ => (c,rebuild G.edgeFinset w io M t c a.lo) := by rfl
  rw [defn]
  cases e : read T c with
  | nil => simp [accepts,e] at non
  | cons i tail =>
    have m : i ∈ read T c := by simp [e]
    have k : Contains (read T c) i.lo := ⟨i,m,MergeIntervals.left_mem (v.1 _ m)⟩
    exact from_edits h sub (works hw h c l i.lo k) opt

theorem correct (tw : WidthAtMostTwo G) (hw : ∀ e ∈ G.edgeFinset, 1 ≤ w e) (io : Bool) :
    ∃ k r, repair univ G.edgeFinset w io = some (k,r) ∧ Output G w io k r := by
  unfold repair
  by_cases low : (univ : Finset V).card < 2
  · rw [if_pos low]
    have no : ∀ x y, ¬ G.Adj x y := by
      intro x y a
      have h := card_le_card (subset_univ ({x,y} : Finset V))
      rw [card_pair a.ne] at h; omega
    have empty : G.edgeFinset = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e m
      induction e using Sym2.ind with
      | _ x y => exact no x y (mem_edgeFinset.mp m)
    exact ⟨0,w,rfl,fun e m => ⟨hw e m,fun _ => le_rfl⟩,fun x y a => (no x y a).elim,
      by simp,fun c => iff_of_true (Nat.zero_le _) (OptimalBudget.monotone (full G _ io) (by simp [empty]))⟩
  · rw [if_neg low]
    obtain ⟨p,x,y,h,t,sub,_⟩ := compiled ((univ : Finset V).card-2) univ G.edgeFinset tw (by omega)
    rw [h]
    exact ⟨_,_,rfl,recover_ok t sub hw io⟩

end Gilbert.RepairOutput
#print axioms Gilbert.RepairOutput.correct
