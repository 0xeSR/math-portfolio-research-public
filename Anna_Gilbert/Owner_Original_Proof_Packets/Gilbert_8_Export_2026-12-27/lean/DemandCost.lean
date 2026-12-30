import DemandMatrix
/-! Q5. Compute the projected cut by an explicit scan of input arcs.
The fallback cuts every arc. The work model charges each matrix cell,
a full adjacency scan and full support scans for the projection. -/
namespace Gilbert.DemandCost
open Gilbert.DemandGraph Gilbert.DemandProjection Gilbert.DemandMatrix
open Gilbert.MulticutTransfer Finset SimpleGraph

variable (D : Data) [DecidableRel D.base.Adj]

def code : W D ↪ (ℕ ⊕ (ℕ × ℕ)) where
  toFun
    | .inl x => .inl x.val
    | .inr (i,j) => .inr (i.val,j.val)
  inj' := by
    rintro (x|⟨i,j⟩) (y|⟨k,l⟩) h <;> simp at h ⊢
    · exact Fin.ext h
    · exact ⟨Fin.ext h.1,Fin.ext h.2⟩

local instance test : DecidableEq (Sym2 (W D)) := fun e f =>
  decidable_of_iff (Sym2.map (code D) e = Sym2.map (code D) f)
    (Sym2.map.injective (code D).injective).eq_iff

def extract (S : Finset (Sym2 (W D))) :=
  if S.card ≤ arcCount D then
    D.base.edgeFinset.filter (fun e => embed D e ∈ S)
  else D.base.edgeFinset

lemma small {S : Finset (Sym2 (W D))} (ok : Cut.MRFeasible (graph D) (money D) S)
    (sz : S.card ≤ m D) :
    D.base.edgeFinset.filter (fun e => embed D e ∈ S) = basePart D S := by
  have k := (small_cut D S sz ok).1
  ext e
  rw [mem_filter]
  constructor
  · exact fun p => mem_preimage.mpr p.2
  · intro a
    exact ⟨mem_edgeFinset.mpr (k a),mem_preimage.mp a⟩

theorem computed {io : Bool} {S : Finset (Sym2 (W D))} (ok : Feasible D io S) :
    extract D S = project D S := by
  have h : Cut.MRFeasible (graph D) (money D) S := by
    unfold Feasible at ok
    split at ok
    · exact ok.mr
    · exact ok
  unfold extract project
  rw [count_eq]
  split
  · exact small D h (by assumption)
  · congr 1; apply Subsingleton.elim

lemma arcs : arcCount D ≤ D.n*D.n := by
  let f := fun p : V D × V D => s(p.1,p.2)
  have onto : Function.Surjective f := by
    intro e
    induction e using Sym2.ind with
    | _ x y => exact ⟨(x,y),rfl⟩
  have t := (card_le_univ D.base.edgeFinset).trans (Fintype.card_le_of_surjective f onto)
  simpa [arcCount,V] using t

def scans (S : Finset (Sym2 (W D))) : ℕ :=
  if S.card ≤ arcCount D then arcCount D*(S.card+1) else arcCount D

def bill (S : Finset (Sym2 (W D))) :=
  D.n*D.n + D.d + (verts D).card + (matrix D).card + scans D S

def costBound (n : ℕ) := n*n+n*n+n^5+n^10+(n*n)*(n*n+1)

theorem price (hn : 2 ≤ D.n) (uniq : Function.Injective (fun i => (D.s i,D.t i)))
    (S : Finset (Sym2 (W D))) : bill D S ≤ costBound D.n := by
  have d := Fintype.card_le_of_injective _ uniq
  simp only [Fintype.card_prod,Fintype.card_fin] at d
  have a := arcs D
  have c := (card_le_univ (verts D)).trans (MulticutTransfer.size D hn uniq)
  have j := matrix_size D hn uniq
  have h : scans D S ≤ (D.n*D.n)*(D.n*D.n+1) := by
    unfold scans
    split
    · exact Nat.mul_le_mul a (by omega)
    · exact a.trans (Nat.le_mul_of_pos_right _ (by omega))
  unfold bill costBound
  omega

end Gilbert.DemandCost
#print axioms Gilbert.DemandCost.computed
#print axioms Gilbert.DemandCost.price
