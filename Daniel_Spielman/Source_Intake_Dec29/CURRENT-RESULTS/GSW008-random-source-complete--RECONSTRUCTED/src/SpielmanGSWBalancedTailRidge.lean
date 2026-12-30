import SpielmanGSWBalancedTailFinal
import SpielmanGSWBalancedTradeoff
set_option maxHeartbeats 2000000
open Finset
open scoped InnerProductSpace BigOperators
namespace SpielmanGSWBalanced
open SpielmanGSWGeneral
noncomputable section
variable {n d:ℕ}
theorem actual_fixed_size_ridge_subgaussian
    (hM:SpielmanGSWBalancedTailScalar.SourceMonotone)
    (X : Fin n→Fin d→ℝ) (φ ξ : ℝ) (hφ : 0<φ) (hφ1 : φ<1) (hξ : 0<ξ)
    (hX : ∀ i,∑ j,(X i j)^2≤ξ^2)
    (z : Vec n) (hz : bounded z) (hc : integerCount z)
    (μ : Vec n) (a : ℝ) (β : Fin d→ℝ) :
    expect (augmented X φ ξ) (fun w=>Real.exp (∑ i, μ i*(w i-z i))) n z none ≤
      Real.exp ((4-2*φ)*((∑ i,(μ i-a-∑ k,X i k*β k)^2)/φ+ξ^2/(1-φ)*(∑ k,(β k)^2))/2) := by
  let b := augmented X φ ξ
  let v := ridgeTest X φ ξ μ a β
  have he := actual_balanced_subgaussian_norm hM b v (4-2*φ) (by linarith)
    (augmented_diff_sq X φ ξ hφ.le hφ1.le hξ hX) z hz hc
  have hcongr : expect b (fun w=>Real.exp (∑ i, μ i*(w i-z i))) n z none =
      expect b (fun w=>Real.exp (obs b v w-obs b v z)) n z none := by
    apply expect_congr_count b _ _ n z none hz hc
    intro w hw
    have hsum := sum_coordinates_eq_of_count z w hw
    dsimp [b,v]
    rw [ridgeTest_obs X φ ξ μ a β hφ hφ1 hξ, ridgeTest_obs X φ ξ μ a β hφ hφ1 hξ]
    congr 1
    simp_rw [mul_sub,sub_mul,sum_sub_distrib,←mul_sum]
    rw [hsum]
    ring
  rw [hcongr]
  exact he.trans_eq (by dsimp [v]; rw [ridgeTest_norm X φ ξ μ a β hφ hφ1])

#print axioms actual_fixed_size_ridge_subgaussian
end
end SpielmanGSWBalanced
