import Std
namespace SmallTreeMoments
set_option maxRecDepth 10000

theorem local_total : (107:Rat)/4 + 481/24 + 133/24 = 157/3 := by decide +kernel
theorem P5_deficit : (85:Rat)/324 - 413/1620 = 1/135 := by decide +kernel
theorem P5_zeroth_moment : ((1:Rat)/135)*(6:Rat)^3/2 = 4/5 := by decide +kernel
theorem full_local_minus_zeroth : (157:Rat)/3 - 4*(4/5) = 737/15 := by decide +kernel
theorem normalization : (2:Rat)/6^4=1/648 := by decide +kernel

#print axioms local_total
#print axioms P5_deficit
#print axioms P5_zeroth_moment
#print axioms full_local_minus_zeroth
#print axioms normalization
end SmallTreeMoments
