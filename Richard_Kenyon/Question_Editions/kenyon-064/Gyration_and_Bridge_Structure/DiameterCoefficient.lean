import Lean
theorem coeff : (1/18 + 2*(1733/1000)/(3*(314/100))-1/(2*(22/7)^2) : Rat) < (18/25)^3 := by decide +kernel
#print axioms coeff
