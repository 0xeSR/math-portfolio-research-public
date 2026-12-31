import Lean
theorem scale_exponent : (128 : Rat) * 4 / 2000 < 1/3 := by decide +kernel
theorem entropy_constants : (3/10 + 32/1000 + 2/100 + 1/10 : Rat) < 1/2 := by decide +kernel
#print axioms scale_exponent
#print axioms entropy_constants
