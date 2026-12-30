import SlotDecode
import GreedyWidth
/-! A single matrix oracle. The graph and its weighting occur in the
correctness specification only. The wrapper supplies the matrix and K.
Charge all ordered input pairs, all ordered slot pairs, and the
oracle's cost. -/
namespace Gilbert.CliqueDriver
open Gilbert.CliqueCut Gilbert.OrdinaryClique Gilbert.CliqueTransfer Gilbert.CliqueMatrix
open Gilbert.FiniteReduction Gilbert.PositiveReduction Gilbert.ReductionSize
open Gilbert.SlotDecode Gilbert.GreedyWidth SimpleGraph Finset

abbrev Oracle := ∀ V : Type, Finset (V × V × ℕ) → ℕ → Bool × ℕ

open scoped Classical in
def Represents {V : Type} (M : Finset (V × V × ℕ)) (G : SimpleGraph V)
    (w : Sym2 V → ℝ) :=
  ∀ x y z, (x,y,z) ∈ M ↔ if G.Adj x y then (z:ℝ) = w s(x,y) else z = 0

def Specification (ask : Oracle) (io : Bool) (f : ℕ → ℕ) (d : ℕ) :=
  ∀ (V : Type) [Finite V] (M : Finset (V × V × ℕ)) (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (K B : ℕ), Represents M G w →
    (∀ e, w e = 2 ∨ w e = (B:ℝ)) →
    ((ask V M K).1 = true ↔ Positive G w K io) ∧
    (ask V M K).2 ≤ f K * (Nat.card V + B + K + 1)^d

theorem matches_graph (I : Inst) [Fintype I.U] [DecidableEq I.U] :
    Represents (grid I) (targetGraph I) (weights I) := by
  intro x y z
  rw [builds,lookup]
  obtain ⟨a,b⟩ := cell_iff I x y
  by_cases e : (targetGraph I).Adj x y
  · simp [e,← b e,eq_comm]
  · have j := not_ne_iff.mp (a.not.mpr e)
    simp [e,j,eq_comm]

variable {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def branch (ask : Oracle) (a b : Fin n) (hk : 2 ≤ k) : Bool × ℕ :=
  let I := encode G a b hk
  letI : Fintype I.U := inferInstanceAs (Fintype (Fin k × Fin n))
  letI : DecidableEq I.U := inferInstanceAs (DecidableEq (Fin k × Fin n))
  let ans := ask (Target I) (grid I) I.K
  (ans.1,Fintype.card (Code I × Code I)+ans.2)

def pre (k n : ℕ) := k*k + n*n + n + 1

def run (ask : Oracle) (k : ℕ) : Bool × ℕ :=
  if hk : 2 ≤ k then
    match pick univ G.Adj with
    | none => (false,pre k n)
    | some p =>
      let r := branch G ask p.1 p.2 hk
      (r.1,pre k n+r.2)
  else (decide (k ≤ n),pre k n)

def time (f : ℕ → ℕ) (d k n : ℕ) := pre k n + total f d 2 k n

lemma fpt_bound (f : ℕ → ℕ) (d : ℕ) : Bound (time f d) :=
  plus (plus (plus (plus (only_k (fun k => k*k)) (times input_n input_n)) input_n)
    (only_k (fun _ => 1))) (fpt f d 2)

lemma branch_ok (a b : Fin n) (ab : G.Adj a b) (hk : 2 ≤ k)
    {ask : Oracle} {io : Bool} {f : ℕ → ℕ} {d : ℕ} (ok : Specification ask io f d) :
    ((branch G ask a b hk).1 = true ↔ ¬ G.CliqueFree k) ∧
    (branch G ask a b hk).2 ≤ total f d 2 k n := by
  let I := encode G a b hk
  letI : Fintype I.U := inferInstanceAs (Fintype (Fin k × Fin n))
  letI : DecidableEq I.U := inferInstanceAs (DecidableEq (Fin k × Fin n))
  obtain ⟨fin,_,vals,eq⟩ := reduce G ab hk
  letI : Finite (Target I) := fin
  obtain ⟨z,r⟩ := ok (Target I) (grid I) (targetGraph I) (weights I) I.K
    (2*I.ell+5) (matches_graph I) (by push_cast; exact vals)
  have u : Fintype.card I.U = k*n := by
    change Fintype.card (Fin k × Fin n) = _
    simp
  have h : Fintype.card (Code I) = slots k n := by
    simp only [slots,gadgets,Code,Network.ECode,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,u]
    rfl
  refine ⟨z.trans (eq io).symm,Nat.add_le_add ?_ (r.trans ?_)⟩
  · change Fintype.card (Code I × Code I) ≤ size k n ^ 2
    rw [Fintype.card_prod,h,← pow_two]
    apply Nat.pow_le_pow_left; unfold size; omega
  · apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (count G a b hk) _) _) _

theorem solves (k : ℕ) {ask : Oracle} {io : Bool} {f : ℕ → ℕ} {d : ℕ}
    (ok : Specification ask io f d) :
    ((run G ask k).1 = true ↔ ¬ G.CliqueFree k) ∧ (run G ask k).2 ≤ time f d k n := by
  unfold run time
  split
  · rename_i hk
    by_cases h : ∃ a b, G.Adj a b
    · obtain ⟨a,b,ab⟩ := h
      obtain ⟨x,_,y,_,e,z⟩ := picked (S:=univ) (P:=G.Adj)
        ⟨a,mem_univ _,b,mem_univ _,ab⟩
      rw [z]
      have g := branch_ok G _ _ e hk ok
      exact ⟨g.1,Nat.add_le_add_left g.2 _⟩
    · push_neg at h
      have l : pick univ G.Adj = none := by simp [pick,first,h]
      rw [l]
      simp [edgeless G h hk]
  · rename_i hk
    have t : (k ≤ n ↔ ¬ G.CliqueFree k) := by
      rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
      · simp
      · rw [cliqueFree_one]
        cases n <;> simp
        infer_instance
    simpa using t

theorem transfer {ask : Oracle} {io : Bool} {f : ℕ → ℕ} {d : ℕ}
    (ok : Specification ask io f d) :
    ∃ e : ℕ, ∃ g : ℕ → ℕ, ∀ (k n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ((run G ask k).1 = true ↔ ¬ G.CliqueFree k) ∧
      (run G ask k).2 ≤ g k * (n+1)^e := by
  obtain ⟨e,g,h⟩ := fpt_bound f d
  refine ⟨e,g,?_⟩
  intro k n G _
  have a := solves G k ok
  exact ⟨a.1,a.2.trans (h k n)⟩

end Gilbert.CliqueDriver
#print axioms Gilbert.CliqueDriver.transfer
