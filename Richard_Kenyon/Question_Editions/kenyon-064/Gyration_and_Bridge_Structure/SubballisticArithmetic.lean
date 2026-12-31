import Lean
theorem log_base_comparison : (46080 : Nat) < 20^4 := by decide +kernel
theorem exponent_comparison : (40 : Rat) * 40/4000 = 2/5 := by decide +kernel
theorem exponent_below_half : (2/5 : Rat) < 1/2 := by decide +kernel
#print axioms log_base_comparison
#print axioms exponent_comparison
#print axioms exponent_below_half
