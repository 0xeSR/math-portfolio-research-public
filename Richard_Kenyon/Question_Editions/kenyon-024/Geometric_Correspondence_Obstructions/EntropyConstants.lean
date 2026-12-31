import Std

namespace EntropyConstants
-- Arithmetic subclaims only; determinant and dynamical entropy proofs are in RESULT.md.
theorem dimer_floor : (5 : Nat) + (2 + 4) = 11 := by decide
theorem dimer_vs_native : (4 : Nat) < 5 := by decide
theorem summed_marginal_coefficients : 19 + 2 = (21 : Nat) := by decide
theorem parent_weight_probability_floor : (1 * 26 + 7 * 2) * 13 = (10 : Nat) * 2 * 26 := by decide
theorem labelled_vs_dimer : (11 : Nat)^13 < 25^10 := by decide
#print axioms dimer_floor
#print axioms dimer_vs_native
#print axioms parent_weight_probability_floor
#print axioms labelled_vs_dimer
end EntropyConstants
