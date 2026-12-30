import SpielmanGSWBalancedTradeoff
open Finset
open scoped BigOperators InnerProductSpace
namespace SpielmanGSWBalanced
open SpielmanGSWGeneral
noncomputable section
variable {n d : ℕ}

/-- Priority order is represented by relabeling all observations and covariates
before running the deterministic max-index pivot walk. -/
def priorityVariance (X : Fin n → Fin d → ℝ) (φ ξ : ℝ)
    (z μ : Vec n) (p : Equiv.Perm (Fin n)) : ℝ :=
  expect (augmented (fun i => X (p i)) φ ξ)
    (fun w => (∑ i, μ (p i) * (w i - z (p i)))^2) n (fun i => z (p i)) none

theorem priority_bound (X : Fin n→Fin d→ℝ) (φ ξ : ℝ)
    (hφ : 0<φ) (hφ1 : φ<1) (hξ : 0<ξ)
    (hX : ∀ i,∑ j,(X i j)^2≤ξ^2)
    (z : Vec n) (hz : bounded z) (hc : integerCount z)
    (μ : Vec n) (a : ℝ) (β : Fin d→ℝ) (p : Equiv.Perm (Fin n)) :
    priorityVariance X φ ξ z μ p ≤
      (4-2*φ)*((∑ i,(μ i-a-∑ k,X i k*β k)^2)/φ+ξ^2/(1-φ)*(∑ k,(β k)^2)) := by
  have hcount : integerCount (fun i => z (p i)) := by
    obtain ⟨k,hk⟩ := hc
    refine ⟨k,?_⟩
    rw [Equiv.sum_comp p (fun i => (z i+1)/2)]
    exact hk
  have h := actual_fixed_size_ridge_variance (fun i => X (p i)) φ ξ hφ hφ1 hξ
    (fun i => hX (p i)) (fun i => z (p i)) (fun i => hz (p i)) hcount
    (fun i => μ (p i)) a β
  rw [Equiv.sum_comp p (fun i => (μ i-a-∑ k,X i k*β k)^2)] at h
  exact h

/-- Any distribution over priority permutations, including uniform priorities,
keeps the same finite-sample ridge bound. -/
theorem actual_mixed_priority_ridge (X : Fin n→Fin d→ℝ) (φ ξ : ℝ)
    (hφ : 0<φ) (hφ1 : φ<1) (hξ : 0<ξ)
    (hX : ∀ i,∑ j,(X i j)^2≤ξ^2)
    (z : Vec n) (hz : bounded z) (hc : integerCount z)
    (μ : Vec n) (a : ℝ) (β : Fin d→ℝ)
    (w : Equiv.Perm (Fin n) → ℝ) (hw : ∀ p, 0≤w p) (hsum : ∑ p,w p=1) :
    (∑ p,w p * priorityVariance X φ ξ z μ p) ≤
      (4-2*φ)*((∑ i,(μ i-a-∑ k,X i k*β k)^2)/φ+ξ^2/(1-φ)*(∑ k,(β k)^2)) := by
  calc
    _ ≤ ∑ p,w p * ((4-2*φ)*((∑ i,(μ i-a-∑ k,X i k*β k)^2)/φ+ξ^2/(1-φ)*(∑ k,(β k)^2))) :=
      sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left
        (priority_bound X φ ξ hφ hφ1 hξ hX z hz hc μ a β p) (hw p))
    _ = _ := by rw [←sum_mul,hsum,one_mul]
#print axioms priority_bound
#print axioms actual_mixed_priority_ridge
end
end SpielmanGSWBalanced
