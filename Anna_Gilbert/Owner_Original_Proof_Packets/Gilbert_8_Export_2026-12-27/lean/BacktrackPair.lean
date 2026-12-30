import IntegerDP
/-! Choosing integer child distances without searching the weight range. -/
namespace Gilbert.BacktrackPair
open Gilbert.IntegerDP Gilbert.IntegerBands Gilbert.IntervalCharge Gilbert.IntervalExistence

def has (i : Bin) (z : ℤ) : Bool := decide (i.lo ≤ z) && (i.ray || decide (z ≤ i.hi))
lemma has_iff (i : Bin) (z : ℤ) : has i z = true ↔ Mem (band i) z := by
  simp [has,Mem,band]

def firstLen (i j : Bin) (z : ℤ) :=
  max i.lo (max (j.lo-z) (if j.ray then 0 else z-j.hi))
def secondLen (i j : Bin) (z : ℤ) :=
  max j.lo (max (firstLen i j z - z) (z - firstLen i j z))

lemma witness (i j : Bin) (z : ℤ) (a : valid i = true) (b : valid j = true)
    (h : has (joinBin i j) z = true) :
    has i (firstLen i j z) = true ∧ has j (secondLen i j z) = true ∧
    Tri (firstLen i j z) (secondLen i j z) z := by
  have u := i.pos
  have v := j.pos
  have answer : has i (firstLen i j z) = true ∧ has j (secondLen i j z) = true ∧
      0 ≤ firstLen i j z ∧ 0 ≤ secondLen i j z ∧ 0 ≤ z ∧
      firstLen i j z ≤ secondLen i j z + z ∧ secondLen i j z ≤ firstLen i j z + z ∧
      z ≤ firstLen i j z + secondLen i j z := by
    cases x : i.ray <;> cases y : j.ray <;>
      simp [joinBin,valid,firstLen,secondLen,has,x,y] at a b h ⊢ <;> omega
  exact ⟨answer.1,answer.2.1,by unfold Tri; exact_mod_cast answer.2.2⟩

structure Pick where
  budget : ℕ
  a : Bin
  b : Bin

def candidates (p q : Table) (c : ℕ) : List Pick :=
  (List.range (c+1)).flatMap fun i =>
    (read p i).flatMap fun a => (read q (c-i)).map fun b => ⟨i,a,b⟩

def op (s : Bool) := if s then joinBin else both
def choose (s : Bool) (p q : Table) (c : ℕ) (z : ℤ) :=
  (candidates p q c).find? fun k => has (op s k.a k.b) z

lemma cand (p q : Table) (c : ℕ) (k : Pick) :
    k ∈ candidates p q c ↔ k.budget ≤ c ∧ k.a ∈ read p k.budget ∧ k.b ∈ read q (c-k.budget) := by
  rcases k with ⟨i,a,b⟩
  simp [candidates,Nat.lt_succ_iff]

theorem found (s : Bool) (p q : Table) {c M : ℕ} (hc : c < M) (z : ℤ)
    (h : Contains (read (make (op s) M p q) c) z) :
    ∃ k, choose s p q c z = some k ∧ k.budget ≤ c ∧ k.a ∈ read p k.budget ∧
      k.b ∈ read q (c-k.budget) ∧ has (op s k.a k.b) z = true := by
  unfold make at h
  rw [lookup hc,(tidy_ok _).2,raw_iff] at h
  obtain ⟨i,l,a,r,b,t,g⟩ := h
  have mem : (⟨i,a,b⟩ : Pick) ∈ candidates p q c := (cand _ _ _ _).mpr ⟨l,r,t⟩
  unfold choose
  cases e : (candidates p q c).find? (fun k => has (op s k.a k.b) z) with
  | none => exact (List.find?_eq_none.mp e _ mem ((has_iff _ _).mpr g)).elim
  | some k =>
    obtain ⟨x,y,w⟩ := (cand _ _ _ _).mp (List.mem_of_find?_eq_some e)
    have ok := List.find?_some e
    exact ⟨k,rfl,x,y,w,ok⟩

end Gilbert.BacktrackPair
#print axioms Gilbert.BacktrackPair.found
#print axioms Gilbert.BacktrackPair.witness
