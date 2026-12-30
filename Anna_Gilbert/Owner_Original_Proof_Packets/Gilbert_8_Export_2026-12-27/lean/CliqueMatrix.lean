import CliqueTransfer
/-! Q4. Explicit enumeration of the finite two-weight reduction and
materialization of every entry in the adjacency matrix. -/
namespace Gilbert.CliqueMatrix
open Gilbert.CliqueCut Gilbert.Network Gilbert.FiniteReduction Gilbert.ReductionSize
open Gilbert.CliqueTransfer Finset

variable (I : Inst)
instance decHard : DecidableEq (HE I) := fun a b => decidable_of_iff (edgeCode I a = edgeCode I b) (edgeCode_inj I).eq_iff

instance decPt [DecidableEq I.U] : DecidableEq (Pt I) := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

def hard : Finset (HE I) :=
  let g := (univ : Finset I.Gad)
  let r := g ×ˢ (univ : Finset (Fin I.m))
  (g.image HE.start) ∪ (g.image HE.fin) ∪
    r.image (fun p => HE.byp p.1 p.2) ∪
    (g ×ˢ (univ : Finset (Fin (I.m+1)))).image (fun p => HE.jump p.1 p.2) ∪
    r.image (fun p => HE.enda p.1 p.2) ∪ r.image (fun p => HE.endb p.1 p.2)

lemma hard_all (e : HE I) : e ∈ hard I := by
  cases e <;> simp [hard]

variable [Fintype I.U] [DecidableEq I.U]

def live : Finset (W I) :=
  let main := ({.inl .S,.inl .T} : Finset (W I)) ∪
    (univ.image (fun x : I.U => Sum.inl (Pt.x x))) ∪
    ((univ : Finset I.Gad) ×ˢ range (2*I.m+2)).image (fun p => Sum.inl (Pt.c p.1 p.2))
  main ∪ (hard I).biUnion (fun e =>
    ((univ : Finset (Fin (I.K+1))) ×ˢ range (len e)).image (fun p => Sum.inr (e,p.1,p.2)))

lemma live_iff (x : W I) : x ∈ live I ↔ active I x := by
  rcases x with (x|⟨e,j,i⟩)
  · cases x <;> simp [live,active]; omega
  · simp [live,active,hard_all]

def coreEnum : Fintype (Core I) :=
  Fintype.subtype (live I) (live_iff I)

def mainAdj (x y : Pt I) : Decidable (soft x y) := by
  cases x <;> cases y <;> unfold soft <;> infer_instance

def baseAdj (x y : W I) : Decidable (adjU x y) := by
  rcases x with (x|⟨e,j,i⟩) <;> rcases y with (y|⟨f,k,l⟩) <;> unfold adjU
  · exact mainAdj I x y
  all_goals infer_instance

def test (x y : Target I) : Decidable ((targetGraph I).Adj x y) := by
  change Decidable (Cut.adj (graph I) (start I) (finish I) I.K x y)
  rcases x with (x|⟨i,b⟩) <;> rcases y with (y|⟨j,c⟩) <;> unfold Cut.adj
  · exact baseAdj I x.val y.val
  all_goals infer_instance

def cell (x y : Target I) : ℕ :=
  letI := test I x y
  if (targetGraph I).Adj x y then
    if x.isRight ∧ y.isRight then 2*I.ell+5 else 2
  else 0

omit [Fintype I.U] in
lemma cell_iff (x y : Target I) :
    (cell I x y ≠ 0 ↔ (targetGraph I).Adj x y) ∧
      ((targetGraph I).Adj x y → (cell I x y : ℝ) = weights I s(x,y)) := by
  unfold cell
  split
  · rename_i h
    simp only [weights,Cut.wt,Sym2.lift_mk]
    split <;> simp [h]
  · simp_all

def matrix : Finset (Target I × Target I × ℕ) :=
  letI := coreEnum I
  ((univ : Finset (Target I)) ×ˢ univ).map
    ⟨fun p => (p.1,p.2,cell I p.1 p.2),by
      intro a b h
      have z := Prod.mk.inj h; exact Prod.ext z.1 (Prod.mk.inj z.2).1⟩

lemma lookup (x y : Target I) (v : ℕ) : (x,y,v) ∈ matrix I ↔ cell I x y = v := by
  letI := coreEnum I
  simp [matrix]

lemma matrix_size : (matrix I).card = Nat.card (Target I) ^ 2 := by
  letI := coreEnum I
  unfold matrix
  rw [card_map,card_product,card_univ,Nat.card_eq_fintype_card,pow_two]

end Gilbert.CliqueMatrix
#print axioms Gilbert.CliqueMatrix.cell_iff
#print axioms Gilbert.CliqueMatrix.matrix_size
