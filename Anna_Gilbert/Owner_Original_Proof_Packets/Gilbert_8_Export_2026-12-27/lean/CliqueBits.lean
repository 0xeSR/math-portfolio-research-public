import BitTape
import BitOrder
import CliqueDriver
namespace Gilbert.CliqueBits
open Gilbert.BitTape Gilbert.BitOrder Gilbert.CliqueCut Gilbert.CliqueMatrix
open Gilbert.OrdinaryClique Gilbert.CliqueTransfer Gilbert.PositiveReduction
open Gilbert.FiniteReduction Gilbert.SlotDecode SimpleGraph

set_option synthInstance.maxSize 512
def order (I : Inst) [Listing I.U] [DecidableEq I.U] : BitOrder.Order (Target I) :=
  letI : DecidableEq (Target I) := fun a b =>
    decidable_of_iff (name I a = name I b) (by
      constructor
      · intro t
        have h := undo_name I a
        rw [t,undo_name] at h
        exact (Option.some.inj h).symm
      · exact congrArg _)
  fromCodes (decode I) (fun v => ⟨name I v,(exact_slot I _ _).mpr rfl⟩)

def Accepts (M : Machine) (io : Bool) (f : ℕ → ℕ) (d : ℕ) :=
  ∀ (V : Type) (o : BitOrder.Order V) (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (c : V → V → ℕ) (K B : ℕ),
    (∀ x y, (c x y ≠ 0 ↔ H.Adj x y) ∧ (H.Adj x y → (c x y : ℝ) = w s(x,y))) →
    (∀ e, w e = 2 ∨ w e = (B:ℝ)) →
    ∃ b : Bool, Runs M (pack (data K o.vs c)) [b]
      (f K * ((pack (data K o.vs c)).length + 1)^d) ∧
      (b = true ↔ Positive H w K io)

def tapeBound (m : ℕ) := (m^2+2)*(m+1)
def work (f : ℕ → ℕ) (d k n : ℕ) :=
  let l := tapeBound (size k n)
  l + f (budget k) * (l+1)^d

lemma work_bound (f : ℕ → ℕ) (d : ℕ) : Bound (work f d) := by
  have b : Bound (fun k n => tapeBound (size k n)) :=
    times (plus (power size_bound 2) (only_k (fun _ => 2)))
      (plus size_bound (only_k (fun _ => 1)))
  exact plus b (times (only_k (fun k => f (budget k))) (power
    (plus b (only_k (fun _ => 1))) d))

variable {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def records (a b : Fin n) (hk : 2 ≤ k) : List ℕ :=
  let I := encode G a b hk
  letI : Listing I.U := inferInstanceAs (Listing (Fin k × Fin n))
  letI : DecidableEq I.U := inferInstanceAs (DecidableEq (Fin k × Fin n))
  data I.K (order I).vs (cell I)

theorem query (a b : Fin n) (ab : G.Adj a b) (hk : 2 ≤ k)
    {M : Machine} {f : ℕ → ℕ} {io : Bool} {d : ℕ} (ok : Accepts M io f d) :
    let ns := records G a b hk
    let x := pack ns
    read x 0 = ns ∧ tick^[x.length] (ns,[]) = ([],x.reverse) ∧
    ∃ z : Bool, ∃ t, Runs M x [z] t ∧ (z = true ↔ ¬G.CliqueFree k) ∧
      x.length + t ≤ work f d k n := by
  let I := encode G a b hk
  letI : Listing I.U := inferInstanceAs (Listing (Fin k × Fin n))
  letI : DecidableEq I.U := inferInstanceAs (DecidableEq (Fin k × Fin n))
  obtain ⟨fin,_,w,r⟩ := reduce G ab hk
  letI : Finite (Target I) := fin
  have len : (order I).vs.length ≤ size k n := by
    rw [BitOrder.length]
    exact (count G a b hk).trans (by unfold size; omega)
  have sz : I.K ≤ size k n := by
    change budget k ≤ _
    unfold size; omega
  have wt (x y : Target I) : cell I x y ≤ size k n := by
    have l : 2*I.ell+5 ≤ size k n := by
      change 2*CliqueTransfer.length n+5 ≤ _
      unfold size; omega
    unfold cell
    split_ifs <;> omega
  obtain ⟨l,j,g⟩ := BitTape.matrix _ _ sz len wt
  obtain ⟨z,t,h⟩ := ok _ (order I) (targetGraph I) (weights I) (cell I) I.K
    (2*I.ell+5) (cell_iff I) (by push_cast; exact w)
  refine ⟨j,g,z,_,t,h.trans (r io).symm,?_⟩
  exact Nat.add_le_add l (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ l) _))

end Gilbert.CliqueBits
#print axioms Gilbert.CliqueBits.query
#print axioms Gilbert.CliqueBits.work_bound
