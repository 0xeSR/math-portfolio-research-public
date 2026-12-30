import MergeIntervals
import TableWork

/-! Q3. A polynomial comparison bound requiring no sorting assumption.
At a node with p candidate pairs, a layer examines at most p² ordered
pairs per pass. Each successful pass reduces its size. -/
namespace Gilbert.IntervalWork
open Gilbert.MergeIntervals Gilbert.TableWork Gilbert.IntervalCharge Gilbert.Network
open Finset

def scans (p : ℕ) := p^3 + p^2

theorem one_layer {A B : Family} {n p : ℕ}
    (s : Steps A B n) (v : Valid A) (size : A.card ≤ p) :
    (n+1)*A.card^2 ≤ scans p := by
  have h := (normalized s v).2.2.1
  calc
    _ ≤ (p+1)*p^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left size _)
    _ = _ := by unfold scans; ring

lemma add_scans (a b : ℕ) : scans a + scans b ≤ scans (a+b) := by
  unfold scans
  nlinarith [Nat.zero_le (a^2*b),Nat.zero_le (b^2*a)]

/-- Include every layer even if it contains no candidates. The first
counter is the number of leaf rows, the second is candidate attempts
and the third bounds all pair comparisons during normalization. -/
inductive Work (M : ℕ) : ℕ → Finset Row → ℕ → ℕ → ℕ → Prop where
  | leaf {f F} (b : Built M 1 f F) : Work M 1 F M 0 0
  | merge {s t F G H h r u w v a b} (l : Work M s F r w a) (k : Work M t G u v b)
      (cert : Built M (s+t) h H) :
      Work M (s+t) H (r+u) (w+v+F.card*G.card) (a+b+M*scans (F.card*G.card))

theorem budget {M n F r w} (count : Count M n F r w) :
    ∃ a, Work M n F (n*M) w a ∧ a ≤ M * scans w := by
  induction count with
  | leaf b => exact ⟨0,by rw [one_mul]; exact .leaf b,Nat.zero_le _⟩
  | @merge s t F G H h r u w v _ _ b l k =>
    obtain ⟨a,left,x⟩ := l
    obtain ⟨z,right,y⟩ := k
    rw [add_mul]
    refine ⟨_,.merge left right b,?_⟩
    apply (Nat.add_le_add (Nat.add_le_add x y) le_rfl).trans
    rw [← mul_add,← mul_add]
    exact Nat.mul_le_mul_left _ ((Nat.add_le_add (add_scans w v) le_rfl).trans (add_scans _ _))

theorem polynomial {M n F r w} (count : Count M n F r w) :
    ∃ a, Work M n F (n*M) w a ∧
      a ≤ M * ((n^2*M^2)^3 + (n^2*M^2)^2) ∧ 2*w ≤ n*(n-1)*M^2 ∧ r ≤ n^2*M := by
  obtain ⟨a,h,b⟩ := budget count
  obtain ⟨_,_,recs,m⟩ := totals count
  have le : w ≤ n^2*M^2 := by omega
  refine ⟨a,h,b.trans ?_,pair_attempts count,recs⟩
  unfold scans
  gcongr

end Gilbert.IntervalWork
#print axioms Gilbert.IntervalWork.polynomial
