import ListWork

/-! One bound in the finite scan and table work model, independent
of the input weight bound. Includes the trivial empty-graph branch. -/
namespace Gilbert.Metered
open Gilbert.RepairOutput Gilbert.GreedyCost Gilbert.DPWork Gilbert.TaggedNet
open Gilbert.ListWork Gilbert.RecoveryWork Gilbert.BagDecision Gilbert.GreedyWidth
open SimpleGraph Finset

/-- One charge for reading the vertex set, for scanning all budgets
including linear list lookups, and for writing all output weights. -/
def wrapper (v M : ℕ) := (v+1)+(M+2)*(M+2)+M

def polynomial (v m : ℕ) :=
  let j := v-2
  let n := 2*j+1
  let M := m+1
  let R := n*M
  wrapper v M + ((j+1)*phase (2*j+2) +
    ((n*(M+cap M R)+n^2*unit M R) +
    (n*charge m M R+n^2*stage n m M R)))

variable {V : Type*} [LinearOrder V]

def bill (S : Finset V) (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) (io : Bool) :=
  let M := D.card+1
  let init := wrapper S.card M
  if S.card < 2 then some init else
    (measured (S.card-2) S D).map fun z => init + (z.2 +
      ((cost D w io M z.1 + rebuildCost D w io M z.1) +
        (forward D w io M z.1 + backward D w io M z.1)))

theorem complete [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {B : ℕ}
    (tw : WidthAtMostTwo G) (w : Sym2 V → ℕ) (io : Bool)
    (hw : ∀ e ∈ G.edgeFinset, 1 ≤ w e) (hi : ∀ e ∈ G.edgeFinset, w e ≤ B) :
    let v := Fintype.card V
    let n := 2*(v-2)+1
    ∃ k r c, repair univ G.edgeFinset w io = some (k,r) ∧
      Output G w io k r ∧ (∀ e ∈ G.edgeFinset, r e ≤ 1+n*B+n*(n*B)) ∧
      bill univ G.edgeFinset w io = some c ∧ c ≤ polynomial v G.edgeFinset.card := by
  by_cases sz : 2 ≤ Fintype.card V
  · let M := G.edgeFinset.card+1
    let j := Fintype.card V-2
    have size : (univ : Finset V).card = j+2 := by rw [card_univ]; unfold j; omega
    obtain ⟨p,k,r,h,l,y,a,b,g⟩ := ExecutableBounds.solve tw sz w hw hi io
    obtain ⟨q,c,d,e,m⟩ := measured_ok j univ G.edgeFinset tw size
    have eq : q = p := Option.some.inj (e.symm.trans h)
    subst q
    obtain ⟨q,u,v,e,t,_,_⟩ := compiled j univ G.edgeFinset tw size
    have eq : q = p := Option.some.inj (e.symm.trans h)
    subst q
    obtain ⟨_,_,_,_,z⟩ := TaggedProof.realizes t G.edgeFinset w
    have bd := z M io (leaves p) le_rfl
    have f := ListWork.bound hw p bd
    have o := extra hw p le_rfl bd
    rw [l] at f o
    have price := Nat.add_le_add (le_trans (Nat.le_add_right _ _) f) o
    let cost0 := wrapper (Fintype.card V) M
    refine ⟨k,r,cost0 + (c + ((cost G.edgeFinset w io M p + rebuildCost G.edgeFinset w io M p) +
      (forward G.edgeFinset w io M p + backward G.edgeFinset w io M p))),
      y,a,b,?_,Nat.add_le_add le_rfl (Nat.add_le_add m (Nat.add_le_add g price))⟩
    unfold bill
    simp only [card_univ,if_neg (not_lt.mpr sz)]
    change (measured j _ _).map _ = _
    rw [d]; rfl
  · obtain ⟨k,r,h,a⟩ := correct tw hw io
    refine ⟨k,r,wrapper (Fintype.card V) (G.edgeFinset.card+1),h,a,?_,?_,Nat.le_add_right _ _⟩
    · intro e m
      induction e using Sym2.ind with
      | _ x y =>
        have g : G.Adj x y := mem_edgeFinset.mp m
        have l := card_le_univ ({x,y} : Finset V)
        rw [card_pair g.ne] at l
        exact (sz l).elim
    · simp [bill,lt_of_not_ge sz]

end Gilbert.Metered
#print axioms Gilbert.Metered.complete
