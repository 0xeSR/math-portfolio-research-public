import PositiveReduction
import ReductionSize

/-! Start at ordinary CLIQUE on an adjacency matrix. For a nonempty
edge set use all n² ordered pairs. Replace a nonedge with a fixed edge.
An edgeless input at k ≥ 2 can be rejected at preprocessing. -/
namespace Gilbert.OrdinaryClique
open SimpleGraph Gilbert.CliqueCut Gilbert.FiniteReduction Gilbert.PositiveReduction
variable {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  {a b : Fin n} (ab : G.Adj a b)

def entry (a b : Fin n) (r : ℕ) : Fin n × Fin n :=
  if h : 1 ≤ r ∧ r ≤ n*n then
    let p := finProdFinEquiv.symm (⟨r-1,by omega⟩ : Fin (n*n))
    if G.Adj p.1 p.2 then p else (a,b)
  else (a,b)

include ab in
lemma sound (r : ℕ) : G.Adj (entry G a b r).1 (entry G a b r).2 := by
  unfold entry
  split
  · dsimp only
    split <;> assumption
  · exact ab

lemma complete (a b x y : Fin n) (h : G.Adj x y) :
    ∃ r, 1 ≤ r ∧ r ≤ n*n ∧ entry G a b r = (x,y) := by
  let i : Fin (n*n) := finProdFinEquiv (x,y)
  have le : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ n*n := ⟨by omega,i.isLt⟩
  refine ⟨i.val+1,le.1,le.2,?_⟩
  rw [entry,dif_pos le]
  change (if G.Adj (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 then
    finProdFinEquiv.symm i else (a,b)) = _
  simp [i,h]

def encode (a b : Fin n) (hk : 2 ≤ k) : Inst where
  U := Fin k × Fin n
  k := k
  m := n*n
  hk := hk
  hm := by have : 1 ≤ n := by have := a.isLt; omega
           exact Nat.mul_le_mul this this
  col := Prod.fst
  a g r := (g.1,(entry G a b r).1)
  b g r := (g.2,(entry G a b r).2)
  ha _ _ := rfl
  hb _ _ := rfl

include ab in
theorem encode_iff (hk : 2 ≤ k) : ¬ G.CliqueFree k ↔ (encode G a b hk).Clique := by
  rw [SimpleGraph.not_cliqueFree_iff]
  constructor
  · rintro ⟨e⟩
    refine ⟨fun i => (i,e i),?_⟩
    intro i j lt
    obtain ⟨r,l,h,z⟩ := complete G a b (e i) (e j) (e.map_rel_iff.mpr (ne_of_lt lt))
    refine ⟨r,l,h,?_,?_⟩ <;> simp [encode,z]
  · rintro ⟨f,h⟩
    let g := fun i : Fin k => (show Fin k × Fin n from f i).2
    have edge (i j : Fin k) (l : i < j) : G.Adj (g i) (g j) := by
      obtain ⟨r,_,_,x,y⟩ := h i j l
      unfold g
      rw [← x,← y]
      exact sound G ab r
    have pair (i j : Fin k) (d : i ≠ j) : G.Adj (g i) (g j) :=
      (lt_or_gt_of_ne d).elim (edge i j) (fun t => (edge j i t).symm)
    refine ⟨⟨⟨g,?_⟩,?_⟩⟩
    · exact fun i j e => by_contra (fun d => (pair i j d).ne e)
    · intro i j
      change G.Adj (g i) (g j) ↔ i ≠ j
      exact ⟨fun e eq => e.ne (congrArg g eq),pair i j⟩

include ab in
theorem reduce (hk : 2 ≤ k) :
    let I := encode G a b hk
    Finite (Target I) ∧ I.K ≤ 2 * (k * k * (k+1)) + k ∧
    (∀ e, weights I e = 2 ∨ weights I e = 2*(I.ell:ℝ)+5) ∧
    ∀ io, ¬ G.CliqueFree k ↔ Positive (targetGraph I) (weights I) I.K io := by
  let I := encode G a b hk
  letI : Fintype I.U := inferInstanceAs (Fintype (Fin k × Fin n))
  obtain ⟨f,p,w,h⟩ := positive_reduction I
  exact ⟨f,p,w,fun io => (encode_iff G ab hk).trans (h io)⟩

omit [DecidableRel G.Adj] in
theorem edgeless (empty : ∀ a b, ¬ G.Adj a b) (hk : 2 ≤ k) : G.CliqueFree k := by
  by_contra h
  obtain ⟨e⟩ := (G.not_cliqueFree_iff k).mp h
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  exact empty (e i) (e j) (e.map_rel_iff.mpr (show i ≠ j by simp [i,j]))

end Gilbert.OrdinaryClique
#print axioms Gilbert.OrdinaryClique.reduce
