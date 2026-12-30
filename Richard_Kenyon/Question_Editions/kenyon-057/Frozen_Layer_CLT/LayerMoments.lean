import Std
namespace LayerMoments
-- Cross-multiplied integral variance 2(1/3-1/4)=1/6.
theorem cube_limit_variance : (6 : Int) * (2 * (4 - 3)) = 12 := by decide
-- Cross-multiplied height factor 3²/6 = 3/2.
theorem microscopic_limit_variance : (2 : Int) * 3^2 = 3*6 := by decide
-- Integer polynomial identity in the finite bridge moment formula.
theorem variance_factor (n : Int) :
    n*n*((2*n)^2 - 1) = (2*n-1)*(n*n*(2*n+1)) := by
  grind
-- Population squared deviations, scaled by 4, for an arithmetic progression.
def sumSquaresCentered (m : Nat) : Int :=
  ((List.range m).map fun (i : Nat) => (2 * (i:Int) - ((m:Int)-1))^2).sum
-- Independent incremental expression for sum of first m squares.
def sumSquares : Nat → Int
  | 0 => 0
  | m+1 => sumSquares m + (m:Int)^2

theorem sumSquaresFormula (m : Nat) :
    6 * sumSquares m = (m:Int)*((m:Int)-1)*(2*(m:Int)-1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    simp only [sumSquares, Int.natCast_succ]
    grind
#print axioms cube_limit_variance
#print axioms microscopic_limit_variance
#print axioms variance_factor
#print axioms sumSquaresFormula
end LayerMoments
