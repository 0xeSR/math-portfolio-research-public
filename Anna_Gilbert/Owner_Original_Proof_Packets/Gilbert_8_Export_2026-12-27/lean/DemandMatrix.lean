import MulticutTransfer
/-! Executable construction of the integer matrix for Q5.
A zero entry denotes absence. -/
namespace Gilbert.DemandMatrix
open Gilbert.DemandGraph Finset
variable (D : Data) [DecidableRel D.base.Adj]

def arcCount := D.base.edgeFinset.card

lemma count_eq : arcCount D = m D := by
  unfold arcCount m
  congr 2; apply Subsingleton.elim

def copies : (Fin D.d × Fin (arcCount D+1)) ↪ DemandGraph.Copy D where
  toFun p := (p.1,⟨p.2.val,by rw [← count_eq]; exact p.2.isLt⟩)
  inj' := by
    intro a b h
    have z := Prod.mk.inj h
    exact Prod.ext z.1 (Fin.ext (congrArg (fun v : Fin (m D + 1) => v.val) z.2))

def verts : Finset (W D) := univ.disjSum (univ.map (copies D))

lemma all (x : W D) : x ∈ verts D := by
  rcases x with a|⟨i,j⟩
  · simp [verts]
  · rw [verts,inr_mem_disjSum,mem_map]
    exact ⟨(i,⟨j.val,by rw [count_eq]; exact j.isLt⟩),mem_univ _,rfl⟩

def testAdj (x y : W D) : Decidable ((graph D).Adj x y) := by
  change Decidable (adj D x y)
  cases x <;> cases y <;> unfold adj <;> infer_instance

omit [DecidableRel D.base.Adj] in
def testHeavy (x y : W D) : Decidable (heavy D x y) := by
  cases x <;> cases y <;> unfold heavy <;> infer_instance

def cell (x y : W D) : ℤ :=
  letI := testAdj D x y
  letI := testHeavy D x y
  if (graph D).Adj x y then |rank D y - rank D x| + if heavy D x y then 1 else 0 else 0

lemma value (x y : W D) :
    (0 < cell D x y ↔ (graph D).Adj x y) ∧
    ((graph D).Adj x y → cell D x y = weight D s(x,y)) ∧
    0 ≤ cell D x y ∧ cell D x y ≤ (D.n:ℤ)+1 := by
  have bound (v : W D) : 0 ≤ rank D v ∧ rank D v ≤ D.n := by
    cases v <;> simp only [rank] <;> omega
  have a := bound x
  have b := bound y
  have i (h : (graph D).Adj x y) : cell D x y = weight D s(x,y) := by
    change cell D x y = cost D x y
    by_cases t : heavy D x y <;> simp [cell,cost,h,t]
  by_cases h : (graph D).Adj x y
  · have k := positive D x y h
    rw [i h]
    refine ⟨iff_of_true k h,fun _ => rfl,by omega,?_⟩
    change cost D x y ≤ _
    rw [cost,abs_eq_max_neg]
    split <;> omega
  · simp [cell,h]; omega

def matrix : Finset (W D × W D × ℤ) :=
  (verts D ×ˢ verts D).map ⟨fun p => (p.1,p.2,cell D p.1 p.2),by
    intro a b h
    have z := Prod.mk.inj h; exact Prod.ext z.1 (Prod.mk.inj z.2).1⟩

theorem entry (x y : W D) (v : ℤ) : (x,y,v) ∈ matrix D ↔ cell D x y = v := by
  simp [matrix,all]

theorem matrix_size (hn : 2 ≤ D.n) (uniq : Function.Injective (fun i => (D.s i,D.t i))) :
    (matrix D).card ≤ D.n^10 := by
  have l := (card_le_univ (verts D)).trans (MulticutTransfer.size D hn uniq)
  unfold matrix
  rw [card_map,card_product,show (10:ℕ) = 5+5 from rfl,pow_add]
  exact Nat.mul_le_mul l l

end Gilbert.DemandMatrix
#print axioms Gilbert.DemandMatrix.entry
#print axioms Gilbert.DemandMatrix.matrix_size
