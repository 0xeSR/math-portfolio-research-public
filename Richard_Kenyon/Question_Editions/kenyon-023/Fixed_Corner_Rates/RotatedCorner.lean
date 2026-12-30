import CornerMacro
open CornerMacro
namespace RotatedCorner
def sides : List Aff := [(4,-5),(3,5),(3,-2),(2,1),(2,1),(2,-13),(1,-3)]
theorem allBernstein : checkRates 1250 321 17 642 (49,-49,0) sides = true := by decide
def xDifferences : List Aff := [(2,1),(1,-3),(2,8),(2,-13)]
def yDifferences : List Aff := [(3,-2),(1,-3),(1,4),(1,-17),(1,18)]
theorem positiveBoundaries :
  (xDifferences++yDifferences).all (endpointPositive 17 642) = true := by decide
theorem residualAxisOrder : (17:Nat)*31 < 642 := by decide
theorem residualAspect : (2:Nat)*321 < 1250 := by decide
theorem cutoff : (4*321-1250:Nat)*642 = 17*(4*321) := by decide
theorem rowThreshold : (1250+321:Nat)*(625+321) ≤ 1250^2 := by decide
theorem fullAllowed : (1250+321:Nat)*321 < 1250^2 := by decide
#print axioms allBernstein
#print axioms positiveBoundaries
#print axioms cutoff
end RotatedCorner
