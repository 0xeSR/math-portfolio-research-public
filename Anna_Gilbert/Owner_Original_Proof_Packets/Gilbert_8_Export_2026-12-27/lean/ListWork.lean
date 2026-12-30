import GreedyCost
/-! Extra list scans, including reads of empty rows and repeated table
evaluation during backtracking. The layer lengths are those of the
actual child tables. -/
namespace Gilbert.ListWork
open Gilbert.GreedyCost Gilbert.RecoveryWork Gilbert.IntegerDP Gilbert.IntegerBands
open Gilbert.TaggedNet Gilbert.DPWork Gilbert.WidthProgram Finset

def scans (M : ℕ) (p : Table) :=
  ∑ c ∈ range M, ∑ i ∈ range (c+1), ((i+2)+(read p i).length*(c-i+2))

def look (M R : ℕ) := M*(M*((M+2)+R*(M+2)))

lemma scan_bound {M R : ℕ} {p : Table} (a : Small p M R) : scans M p ≤ look M R := by
  unfold scans look
  calc
    _ ≤ ∑ _ ∈ range M, M*((M+2)+R*(M+2)) := by
      apply sum_le_sum
      intro c k
      have h := mem_range.mp k
      calc
        _ ≤ ∑ _ ∈ range (c+1), ((M+2)+R*(M+2)) := by
          apply sum_le_sum
          intro i j
          have t := mem_range.mp j
          have v := a i (by omega)
          exact Nat.add_le_add (by omega) (Nat.mul_le_mul v (by omega))
        _ ≤ _ := by simp only [sum_const,card_range,smul_eq_mul]; exact Nat.mul_le_mul_right _ h
    _ = _ := by simp

variable {V : Type*} [LinearOrder V] {D : Finset (Sym2 V)} {w : Sym2 V → ℕ}
    {io : Bool} {M R : ℕ}

def forward (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) (io : Bool) (M : ℕ) : TaggedNet.Tree V → ℕ
  | .tip _ _ => D.card + 1
  | .par p q | .ser p q => forward D w io M p + forward D w io M q +
      (M+1+scans M (tab D w io M p))

def charge (m M R : ℕ) := m + 1 + (M+1+look M R)

theorem bound (hw : ∀ e ∈ D, 1 ≤ w e) (t : TaggedNet.Tree V)
    (a : Every (fun u => Records M io u ≤ R) (view D w t)) :
    forward D w io M t + (M+1+look M R) ≤ leaves t * charge D.card M R := by
  induction t with
  | tip => simp [forward,leaves,charge]
  | par p q l r | ser p q l r =>
    rw [view,Every] at a
    have x := l a.2.1
    have y := r a.2.2
    have k := scan_bound (bounded D w hw io p (here a.2.1))
    rw [forward,leaves,add_mul]
    omega

def overhead (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) (io : Bool) (M : ℕ)
    (p q : TaggedNet.Tree V) :=
  forward D w io M p + forward D w io M q + (M+1+scans M (tab D w io M p)) +
    traversal p + D.card*((keys p).card+1)

def backward (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) (io : Bool) (M : ℕ) : TaggedNet.Tree V → ℕ
  | .tip _ _ => D.card + 1
  | .par p q | .ser p q =>
      backward D w io M p + backward D w io M q + overhead D w io M p q

def stage (N m M R : ℕ) := charge m M R + (M+1+look M R) + (2+N^2) + m*(N+1)

theorem extra (hw : ∀ e ∈ D, 1 ≤ w e) (t : TaggedNet.Tree V) {N : ℕ}
    (size : leaves t ≤ N) (a : Every (fun u => Records M io u ≤ R) (view D w t)) :
    backward D w io M t ≤ (leaves t)^2 * stage N D.card M R := by
  induction t with
  | tip => simp [backward,leaves,stage,charge]; omega
  | par p q l r | ser p q l r =>
    rw [view,Every] at a
    rw [leaves] at size
    have x := l (by omega) a.2.1
    have y := r (by omega) a.2.2
    have s := bound hw p a.2.1
    have k := bound hw q a.2.2
    have h := scan_bound (bounded D w hw io p (here a.2.1))
    have z := traverse p (N:=N) (by omega)
    have m := key_bound p
    have pp := positive p
    have qq := positive q
    rw [backward,leaves]
    refine (Nat.add_le_add (Nat.add_le_add x y) ?_).trans (square _ _ _ pp qq)
    have top : 0 < leaves p + leaves q := by omega
    have one := Nat.le_mul_of_pos_left (M+1+look M R) top
    have two := Nat.mul_le_mul_right (2+N^2) (Nat.le_add_right (leaves p) (leaves q))
    have three := Nat.le_mul_of_pos_left (D.card*(N+1)) top
    have four := Nat.mul_le_mul_left D.card (show (keys p).card+1 ≤ N+1 by omega)
    unfold overhead stage
    rw [mul_add (leaves p + leaves q),mul_add (leaves p + leaves q),mul_add (leaves p + leaves q),add_mul (leaves p) (leaves q) (charge _ _ _)]
    omega

end Gilbert.ListWork
#print axioms Gilbert.ListWork.extra
