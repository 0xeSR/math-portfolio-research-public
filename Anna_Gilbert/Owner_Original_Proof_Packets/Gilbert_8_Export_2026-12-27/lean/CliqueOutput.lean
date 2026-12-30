import CliqueMatrix
/-! Count every output entry for the reduction from an ordinary graph. -/
namespace Gilbert.CliqueOutput
open Gilbert.OrdinaryClique Gilbert.CliqueMatrix Gilbert.CliqueTransfer Gilbert.FiniteReduction

variable {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def output (a b : Fin n) (hk : 2 ≤ k) :=
  let I := encode G a b hk
  letI : Fintype I.U := inferInstanceAs (Fintype (Fin k × Fin n))
  letI : DecidableEq I.U := inferInstanceAs (DecidableEq (Fin k × Fin n))
  matrix I

lemma writes (a b : Fin n) (hk : 2 ≤ k) :
    (output G a b hk).card ≤ size k n ^ 2 := by
  unfold output
  rw [matrix_size]
  apply Nat.pow_le_pow_left
  exact (count G a b hk).trans (by unfold size; omega)

theorem transfer (a b : Fin n) (ab : G.Adj a b) (hk : 2 ≤ k)
    {solve : Solver} {io : Bool} {f : ℕ → ℕ} {d : ℕ} (ok : Correct solve io f d) :
    let I := encode G a b hk
    let out := solve (Target I) (targetGraph I) (weights I) I.K
    (out.1 = true ↔ ¬ G.CliqueFree k) ∧
    (output G a b hk).card + out.2 ≤ total f d 2 k n :=
  query G a b ab hk ok 2 _ (writes G a b hk)

end Gilbert.CliqueOutput
#print axioms Gilbert.CliqueOutput.transfer
