import SpielmanGSWBalancedTailRidge
import SpielmanGSWBalancedTailMonotone
open Finset Submodule
open scoped InnerProductSpace BigOperators
namespace SpielmanGSWBalanced
open SpielmanGSWGeneral SpielmanGSWBalancedTailScalar
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n d:ℕ}

/-- Actual finite fixed-size GSW, now with scalar source monotonicity
proved internally rather than a premise. -/
theorem all_balanced_subgaussian (b:Fin n→E) (v:E) (K:ℝ) (hK:0≤K)
    (hb:∀i j,i≠j→‖b i-b j‖^2≤K) (z:Vec n) (hz:bounded z) (hc:integerCount z) :
    expect b (fun w=>Real.exp (obs b v w-obs b v z)) n z none≤
      Real.exp (K*energy (diffSpan b (alive z)) v/2) :=
  actual_balanced_subgaussian source_monotone_proved b v K hK hb z hz hc

theorem all_balanced_subgaussian_norm (b:Fin n→E) (v:E) (K:ℝ) (hK:0≤K)
    (hb:∀i j,i≠j→‖b i-b j‖^2≤K) (z:Vec n) (hz:bounded z) (hc:integerCount z) :
    expect b (fun w=>Real.exp (obs b v w-obs b v z)) n z none≤Real.exp (K*‖v‖^2/2) :=
  actual_balanced_subgaussian_norm source_monotone_proved b v K hK hb z hz hc

theorem all_fixed_size_ridge_subgaussian
    (X : Fin n→Fin d→ℝ) (φ ξ : ℝ) (hφ : 0<φ) (hφ1 : φ<1) (hξ : 0<ξ)
    (hX : ∀ i,∑ j,(X i j)^2≤ξ^2)
    (z : Vec n) (hz : bounded z) (hc : integerCount z)
    (μ : Vec n) (a : ℝ) (β : Fin d→ℝ) :
    expect (augmented X φ ξ) (fun w=>Real.exp (∑ i, μ i*(w i-z i))) n z none ≤
      Real.exp ((4-2*φ)*((∑ i,(μ i-a-∑ k,X i k*β k)^2)/φ+ξ^2/(1-φ)*(∑ k,(β k)^2))/2) :=
  actual_fixed_size_ridge_subgaussian source_monotone_proved X φ ξ hφ hφ1 hξ hX z hz hc μ a β

#print axioms all_balanced_subgaussian
#print axioms all_balanced_subgaussian_norm
#print axioms all_fixed_size_ridge_subgaussian
end
end SpielmanGSWBalanced
