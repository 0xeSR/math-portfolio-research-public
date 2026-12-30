import RankMetric
/-! Q5. Vertices of the base DAG are given in topological order.
Each demand receives more private vertices than there are arcs. -/
namespace Gilbert.DemandGraph
open Gilbert.RankMetric Gilbert.Cut Gilbert.Q5 SimpleGraph Finset
open scoped Classical

structure Data where
  n : ℕ
  d : ℕ
  base : SimpleGraph (Fin n)
  s : Fin d → Fin n
  t : Fin d → Fin n
  lt : ∀ i, s i < t i

variable (D : Data)
abbrev V := Fin D.n
noncomputable def m := D.base.edgeFinset.card
abbrev Copy := Fin D.d × Fin (m D + 1)
abbrev W := V D ⊕ Copy D

def adj : W D → W D → Prop
  | .inl x,.inl y => D.base.Adj x y
  | .inl x,.inr j | .inr j,.inl x => x = D.s j.1 ∨ x = D.t j.1
  | .inr _,.inr _ => False

def graph : SimpleGraph (W D) where
  Adj := adj D
  symm := by
    rintro (x|j) (y|k) h
    · exact D.base.symm h
    · exact h
    · exact h
    · exact h
  loopless := by
    rintro (x|j) h
    · exact D.base.loopless x h
    · exact h

def rank : W D → ℤ
  | .inl x => x.val
  | .inr _ => D.n

def proj : W D → V D
  | .inl x => x
  | .inr j => D.t j.1

def heavy : W D → W D → Prop
  | .inl x,.inr j | .inr j,.inl x => x = D.s j.1
  | _,_ => False

noncomputable def cost (x y : W D) : ℤ :=
  |rank D y - rank D x| + if heavy D x y then 1 else 0

lemma symmetric (x y : W D) : cost D x y = cost D y x := by
  unfold cost
  rw [abs_sub_comm]
  cases x <;> cases y <;> rfl

noncomputable def weight : Sym2 (W D) → ℤ := Sym2.lift ⟨cost D,symmetric D⟩
noncomputable def money (e : Sym2 (W D)) : ℝ := weight D e

theorem positive (x y : W D) (h : (graph D).Adj x y) : 1 ≤ weight D s(x,y) := by
  change 1 ≤ cost D x y
  have ne : rank D x ≠ rank D y := by
    rcases x with x|j <;> rcases y with y|k
    · have d := (show D.base.Adj x y from h).ne
      simp only [rank]; omega
    · simp only [rank]; omega
    · simp only [rank]; omega
    · exact False.elim h
  unfold cost
  rw [abs_eq_max_neg]
  split <;> omega

theorem unit_deficit {x y : W D} (p : (graph D).Walk x y)
    (broken : wt (weight D) p < weight D s(x,y)) : weight D s(x,y) - wt (weight D) p = 1 := by
  have k : |rank D y - rank D x| ≤ wt (weight D) p := by
    apply wt_ge
    intro a b _
    change _ ≤ cost D a b
    unfold cost
    split <;> omega
  change wt (weight D) p < cost D x y at broken
  change cost D x y - _ = 1
  unfold cost at *
  split_ifs at * <;> omega

abbrev Arc := Sym2 (V D)
def forward (F : Finset (Arc D)) (x y : V D) :=
  D.base.Adj x y ∧ x < y ∧ s(x,y) ∉ F

abbrev Reach (F : Finset (Arc D)) := Relation.ReflTransGen (forward D F)
def Multicut (F : Finset (Arc D)) :=
  ↑F ⊆ D.base.edgeSet ∧ ∀ i, ¬ Reach D F (D.s i) (D.t i)

def embed : Arc D ↪ Sym2 (W D) :=
  ⟨Sym2.map Sum.inl,Sym2.map.injective Sum.inl_injective⟩

def rel (F : Finset (Arc D)) (x y : W D) := Reach D F (proj D x) (proj D y)

noncomputable def fixed (F : Finset (Arc D)) := price (rank D) (rel D F)

lemma tight_base (F : Finset (Arc D)) (x y : V D) (h : D.base.Adj x y) (f : s(x,y) ∉ F) :
    Tight (rank D) (rel D F) (.inl x) (.inl y) := by
  have ne : x.val ≠ y.val := fun e => h.ne (Fin.ext e)
  constructor
  · intro le
    simp only [rank] at le
    exact Relation.ReflTransGen.single (show forward D F x y from ⟨h,by change x.val < y.val; omega,f⟩)
  · intro le
    simp only [rank] at le
    exact Relation.ReflTransGen.single (show forward D F y x from
      ⟨h.symm,by change y.val < x.val; omega,by rwa [Sym2.eq_swap]⟩)

lemma private_eq (F : Finset (Arc D)) (cut : Multicut D F) (x : V D) (j : Copy D)
    (h : x = D.s j.1 ∨ x = D.t j.1) :
    gap (rank D) (rel D F) (.inl x) (.inr j) = cost D (.inl x) (.inr j) := by
  have le : rank D (.inl x) < rank D (.inr j) := by simp only [rank]; omega
  unfold gap cost
  rcases h with rfl|rfl
  · have b : ¬ Tight (rank D) (rel D F) (.inl (D.s j.1)) (.inr j) :=
      fun a => cut.2 j.1 (a.1 le.le)
    simp [b,heavy]
  · have b : Tight (rank D) (rel D F) (.inl (D.t j.1)) (.inr j) :=
      ⟨fun _ => Relation.ReflTransGen.refl,fun h => (le.not_ge h).elim⟩
    simp [b,heavy,(D.lt j.1).ne.symm]

theorem repair_of_cut (F : Finset (Arc D)) (cut : Multicut D F) :
    IOMRFeasible (graph D) (money D) (F.map (embed D)) := by
  have good (x y : W D) (h : (graph D).Adj x y) :
      cost D x y ≤ gap (rank D) (rel D F) x y ∧
      (s(x,y) ∉ F.map (embed D) → gap (rank D) (rel D F) x y = cost D x y) := by
    rcases x with x|j <;> rcases y with y|k
    · unfold gap cost
      simp only [heavy,if_false,add_zero]
      constructor
      · split <;> omega
      · intro out
        have f : s(x,y) ∉ F := fun e => out (mem_map.mpr ⟨s(x,y),e,rfl⟩)
        rw [if_pos (tight_base D F x y h f),add_zero]
    · rw [private_eq D F cut x k h]; exact ⟨le_rfl,fun _ => rfl⟩
    · rw [gap_symm,symmetric,private_eq D F cut y j h]; exact ⟨le_rfl,fun _ => rfl⟩
    · exact False.elim h
  refine ⟨?_,fixed D F,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨a,k,rfl⟩ := mem_map.mp he
    have t := cut.1 k
    induction a using Sym2.ind with
    | _ x y => exact t
  · intro e
    induction e using Sym2.ind with
    | _ x y =>
      change 0 ≤ ((gap (rank D) (rel D F) x y : ℤ) : ℝ)
      unfold gap
      split <;> positivity
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      change ((cost D x y : ℤ) : ℝ) ≤ ((gap (rank D) (rel D F) x y : ℤ) : ℝ)
      exact_mod_cast (good x y he).1
  · intro e he out
    induction e using Sym2.ind with
    | _ x y =>
      change ((gap (rank D) (rel D F) x y : ℤ) : ℝ) = ((cost D x y : ℤ) : ℝ)
      rw [(good x y he).2 out]
  · exact valid _ _ _ (fun _ => Relation.ReflTransGen.refl) (fun _ _ _ a b =>
      Relation.ReflTransGen.trans a b)

end Gilbert.DemandGraph
#print axioms Gilbert.DemandGraph.unit_deficit
#print axioms Gilbert.DemandGraph.repair_of_cut
