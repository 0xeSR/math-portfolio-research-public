import OrdinaryClique
/-! Q4. Parameterized time-bound arithmetic and the one-query transfer
from a correct repair solver. The supplied time bound is in the matrix
model. Effectiveness and accounting for individual machine operations
are external to the oracle statement. -/
namespace Gilbert.CliqueTransfer
open Gilbert.OrdinaryClique Gilbert.FiniteReduction Gilbert.PositiveReduction
open Gilbert.CliqueCut SimpleGraph

def Bound (t : ℕ → ℕ → ℕ) := ∃ d : ℕ, ∃ f : ℕ → ℕ, ∀ k n, t k n ≤ f k * (n+1)^d

lemma only_k (f : ℕ → ℕ) : Bound (fun k _ => f k) :=
  ⟨0,f,by simp⟩

lemma input_n : Bound (fun _ n => n) := ⟨1,fun _ => 1,by simp⟩

lemma plus {a b} (ha : Bound a) (hb : Bound b) :
    Bound (fun k n => a k n + b k n) := by
  obtain ⟨d,f,h⟩ := ha
  obtain ⟨e,g,l⟩ := hb
  refine ⟨d+e,fun k => f k + g k,?_⟩
  intro k n
  rw [add_mul]
  exact Nat.add_le_add ((h k n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
    ((l k n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))

lemma times {a b} (ha : Bound a) (hb : Bound b) :
    Bound (fun k n => a k n * b k n) := by
  obtain ⟨d,f,h⟩ := ha
  obtain ⟨e,g,l⟩ := hb
  refine ⟨d+e,fun k => f k * g k,?_⟩
  intro k n
  rw [pow_add,mul_mul_mul_comm]
  exact Nat.mul_le_mul (h k n) (l k n)

lemma power {a} (ha : Bound a) (r : ℕ) : Bound (fun k n => a k n ^ r) := by
  obtain ⟨d,f,h⟩ := ha
  refine ⟨d*r,fun k => f k ^ r,?_⟩
  intro k n
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (h k n) _

def gadgets (k : ℕ) :=
  Fintype.card ({g : Fin k × Fin k // g.1 < g.2} × Fin (k+1))
def budget (k : ℕ) := 2*gadgets k+k
def length (n : ℕ) := n*n+(n*n+1)^2+4
def slots (k n : ℕ) :=
  2 + (k*n + (gadgets k * (2*(n*n)+2) +
    gadgets k * (6 * (n*n+1)) * ((budget k+1) * length n))) + (budget k+1)*2

lemma slot_bound : Bound slots := by
  have C (c : ℕ) : Bound (fun _ _ => c) := only_k _
  have m := times input_n input_n
  have l : Bound (fun _ n => length n) := plus (plus m (power (plus m (C 1)) 2)) (C 4)
  have b := only_k (fun k => budget k+1)
  have g := only_k gadgets
  exact plus (plus (C 2) (plus (times (only_k id) input_n)
    (plus (times g (plus (times (C 2) m) (C 2)))
      (times (times g (times (C 6) (plus m (C 1)))) (times b l))))) (times b (C 2))

def size (k n : ℕ) := slots k n + (2*length n+5) + budget k + 1

lemma size_bound : Bound size := by
  have C (c : ℕ) : Bound (fun _ _ => c) := only_k _
  have m := times input_n input_n
  have l : Bound (fun _ n => length n) := plus (plus m (power (plus m (C 1)) 2)) (C 4)
  exact plus (plus (plus slot_bound (plus (times (C 2) l) (C 5))) (only_k budget)) (C 1)

def total (f : ℕ → ℕ) (d r k n : ℕ) :=
  size k n ^ r + f (budget k) * size k n ^ d

lemma fpt (f : ℕ → ℕ) (d r : ℕ) : Bound (total f d r) :=
  plus (power size_bound r) (times (only_k (fun k => f (budget k))) (power size_bound d))

variable {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma count (a b : Fin n) (hk : 2 ≤ k) :
    Nat.card (Target (encode G a b hk)) ≤ slots k n := by
  let I := encode G a b hk
  letI : Fintype I.U := inferInstanceAs (Fintype (Fin k × Fin n))
  have h := ReductionSize.vertex_count I
  have u : Fintype.card I.U = k*n := by
    change Fintype.card (Fin k × Fin n) = _
    simp
  dsimp only at h
  rw [u] at h
  exact h

abbrev Solver := ∀ V : Type, SimpleGraph V → (Sym2 V → ℝ) → ℕ → Bool × ℕ

def Correct (solve : Solver) (io : Bool) (f : ℕ → ℕ) (d : ℕ) :=
  ∀ (V : Type) [Finite V] (H : SimpleGraph V) (w : Sym2 V → ℝ) (K B : ℕ),
    (∀ e, w e = 2 ∨ w e = (B:ℝ)) →
    ((solve V H w K).1 = true ↔ Positive H w K io) ∧
    (solve V H w K).2 ≤ f K * (Nat.card V + B + K + 1)^d

theorem query (a b : Fin n) (ab : G.Adj a b) (hk : 2 ≤ k)
    {solve : Solver} {io : Bool} {f : ℕ → ℕ} {d : ℕ} (ok : Correct solve io f d)
    (r build : ℕ) (work : build ≤ size k n ^ r) :
    let I := encode G a b hk
    let out := solve (Target I) (targetGraph I) (weights I) I.K
    (out.1 = true ↔ ¬ G.CliqueFree k) ∧ build + out.2 ≤ total f d r k n := by
  let I := encode G a b hk
  obtain ⟨fin,_,vals,eq⟩ := reduce G ab hk
  letI : Finite (Target I) := fin
  obtain ⟨correct,tm⟩ := ok (Target I) (targetGraph I) (weights I) I.K (2*I.ell+5)
    (by push_cast; exact vals)
  refine ⟨correct.trans (eq io).symm,Nat.add_le_add work (tm.trans ?_)⟩
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (count G a b hk) _) _) _

end Gilbert.CliqueTransfer
#print axioms Gilbert.CliqueTransfer.query
#print axioms Gilbert.CliqueTransfer.fpt
