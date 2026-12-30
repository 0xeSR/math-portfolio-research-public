import TableBounds
import Rebuild

/-! Reconstruction may recompute child tables. Count every such call
and bound the number of candidate tuples even if all splits are scanned. -/
namespace Gilbert.RecoveryWork
open Gilbert.DPWork Gilbert.IntegerDP Gilbert.BacktrackPair Gilbert.IntegerBands
open Gilbert.WidthProgram Gilbert.TaggedNet Finset

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
lemma positive (t : TaggedNet.Tree V) : 1 ≤ leaves t := by
  induction t with
  | tip => exact le_rfl
  | par _ _ a b | ser _ _ a b => rw [leaves]; omega

lemma length {M R : ℕ} {p q : Table} (a : Small p M R) (b : Small q M R) :
    (∑ c ∈ range M, (candidates p q c).length) ≤ M * (M * (R*R)) := by
  calc
    _ ≤ ∑ _c ∈ range M, M * (R*R) := by
      apply sum_le_sum
      intro c hc
      have h := mem_range.mp hc
      unfold candidates
      refine le_trans (flat_limit _ _ (R*R) ?_) (by rw [List.length_range]; exact Nat.mul_le_mul_right _ h)
      intro i l
      have := List.mem_range.mp l
      refine le_trans (flat_limit _ _ R ?_) (Nat.mul_le_mul_right _ (a i (by omega)))
      intro x _
      rw [List.length_map]
      exact b _ (by omega)
    _ = _ := by simp

def expense (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) (io : Bool) (M : ℕ)
    (p q : TaggedNet.Tree V) :=
  cost D w io M p + cost D w io M q +
    ∑ c ∈ range M, (candidates (tab D w io M p) (tab D w io M q) c).length

def rebuildCost (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) (io : Bool) (M : ℕ) : TaggedNet.Tree V → ℕ
  | .tip _ _ => 1
  | .par p q | .ser p q => rebuildCost D w io M p + rebuildCost D w io M q + expense D w io M p q

def unit (M R : ℕ) := M + cap M R + M*(M*(R*R)) + 1

variable {D : Finset (Sym2 V)} {w : Sym2 V → ℕ} {io : Bool} {M R : ℕ}

lemma local_cost (hw : ∀ e ∈ D, 1 ≤ w e) (p q : TaggedNet.Tree V)
    (a : Every (fun t => Records M io t ≤ R) (view D w p))
    (b : Every (fun t => Records M io t ≤ R) (view D w q)) :
    expense D w io M p q ≤ (leaves p + leaves q)*unit M R := by
  have x := total D w hw io p M R a
  have y := total D w hw io q M R b
  have v := length (bounded D w hw io p (here a)) (bounded D w hw io q (here b))
  have d : 1 ≤ leaves p + leaves q := by have := positive p; omega
  unfold expense unit
  rw [mul_add,mul_add,add_mul (leaves p) (leaves q) (M+cap M R)]
  have h := Nat.le_mul_of_pos_left (M*(M*(R*R))) d
  omega

lemma square (a b X : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a^2*X + b^2*X + (a+b)*X ≤ (a+b)^2*X := by
  rw [← add_mul,← add_mul]
  apply Nat.mul_le_mul_right
  nlinarith

theorem overhead (hw : ∀ e ∈ D, 1 ≤ w e) (t : TaggedNet.Tree V)
    (bound : Every (fun p => Records M io p ≤ R) (view D w t)) :
    rebuildCost D w io M t ≤ (leaves t)^2 * unit M R := by
  induction t with
  | tip a b => simp [rebuildCost,leaves,unit]
  | par p q l r | ser p q l r =>
    rw [view,Every] at bound
    obtain ⟨_,a,b⟩ := bound
    rw [rebuildCost,leaves]
    exact (Nat.add_le_add (Nat.add_le_add (l a) (r b)) (local_cost hw p q a b)).trans
      (square _ _ _ (positive p) (positive q))

end Gilbert.RecoveryWork
#print axioms Gilbert.RecoveryWork.overhead
