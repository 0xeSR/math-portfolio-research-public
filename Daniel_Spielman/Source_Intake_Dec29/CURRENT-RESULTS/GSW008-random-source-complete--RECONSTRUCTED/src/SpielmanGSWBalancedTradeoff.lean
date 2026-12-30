import SpielmanGSWBalancedCovariance
import SpielmanGSWBalancedExactCount
import SpielmanGSWAugmentedCovariance
import Mathlib.Tactic
open Finset
open scoped InnerProductSpace BigOperators
namespace SpielmanGSWBalanced
open SpielmanGSWGeneral
noncomputable section
variable {n d : ℕ}

/-- Squared diameter of the actual augmented vectors. The unique private
    coordinates contribute precisely 2φ, and the covariate part ≤4(1−φ). -/
theorem augmented_diff_sq (X : Fin n→Fin d→ℝ) (φ ξ : ℝ)
    (hφ : 0≤φ) (hφ1 : φ≤1) (hξ : 0<ξ)
    (hX : ∀ i,∑ j,(X i j)^2≤ξ^2) (i j : Fin n) (hij : i≠j) :
    ‖augmented X φ ξ i-augmented X φ ξ j‖^2≤4-2*φ := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_sum_type]
  simp only [WithLp.ofLp_sub,Pi.sub_apply,augmented,WithLp.ofLp_toLp,Sum.elim_inl,Sum.elim_inr]
  have hp : (∑ k : Fin n,((if i=k then Real.sqrt φ else 0)-(if j=k then Real.sqrt φ else 0))^2)=2*φ := by
    have he (k : Fin n) : ((if i=k then Real.sqrt φ else 0)-(if j=k then Real.sqrt φ else 0))^2 =
        (if i=k then φ else 0)+(if j=k then φ else 0) := by
      by_cases hi : i=k <;> by_cases hj : j=k
      · exact False.elim (hij (hi.trans hj.symm))
      · simp [hi,hj,Real.sq_sqrt hφ]
      · simp [hi,hj,Real.sq_sqrt hφ]
      · simp [hi,hj]
    simp_rw [he,sum_add_distrib]
    simp [eq_comm]
    ring
  rw [hp]
  have hc : (∑ k : Fin d,(Real.sqrt (1-φ)/ξ*X i k-Real.sqrt (1-φ)/ξ*X j k)^2)=
      (1-φ)/ξ^2*∑ k,(X i k-X j k)^2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    have he : Real.sqrt (1-φ)/ξ*X i k-Real.sqrt (1-φ)/ξ*X j k =
        Real.sqrt (1-φ)/ξ*(X i k-X j k) := by ring
    rw [he,mul_pow,div_pow,Real.sq_sqrt (sub_nonneg.mpr hφ1)]
  rw [hc]
  have hs : ∑ k,(X i k-X j k)^2≤4*ξ^2 := by
    calc
      _ ≤ ∑ k : Fin d, (2*(X i k)^2+2*(X j k)^2) :=
        sum_le_sum fun k _=>by nlinarith [sq_nonneg (X i k+X j k)]
      _ ≤ _ := by rw [sum_add_distrib,←mul_sum,←mul_sum]; linarith [hX i,hX j]
  have hmul := mul_le_mul_of_nonneg_left hs (div_nonneg (sub_nonneg.mpr hφ1) (sq_nonneg ξ))
  have he : ((1-φ)/ξ^2)*(4*ξ^2)=4*(1-φ) := by field_simp [hξ.ne']
  rw [he] at hmul
  linarith

def ridgeTest (X : Fin n→Fin d→ℝ) (φ ξ : ℝ) (μ : Vec n) (a : ℝ)
    (β : Fin d→ℝ) : AugSpace n d :=
  WithLp.toLp 2 (fun j=>Sum.elim
    (fun i=>(μ i-a-∑ k,X i k*β k)/Real.sqrt φ)
    (fun k=>ξ/Real.sqrt (1-φ)*β k) j)

theorem ridgeTest_norm (X : Fin n→Fin d→ℝ) (φ ξ : ℝ) (μ : Vec n) (a : ℝ)
    (β : Fin d→ℝ) (hφ : 0<φ) (hφ1 : φ<1) :
    ‖ridgeTest X φ ξ μ a β‖^2=
      (∑ i,(μ i-a-∑ k,X i k*β k)^2)/φ+ξ^2/(1-φ)*(∑ k,(β k)^2) := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_sum_type]
  simp only [ridgeTest,WithLp.ofLp_toLp,Sum.elim_inl,Sum.elim_inr,mul_pow,div_pow,
    Real.sq_sqrt hφ.le,Real.sq_sqrt (sub_nonneg.mpr hφ1.le),Finset.sum_div,←mul_sum]

theorem ridgeTest_inner (X : Fin n→Fin d→ℝ) (φ ξ : ℝ) (μ : Vec n) (a : ℝ)
    (β : Fin d→ℝ) (hφ : 0<φ) (hφ1 : φ<1) (hξ : 0<ξ) (i : Fin n) :
    ⟪augmented X φ ξ i,ridgeTest X φ ξ μ a β⟫_ℝ = μ i-a := by
  rw [PiLp.inner_apply,Fintype.sum_sum_type]
  change (∑ k : Fin n,(μ k-a-∑ l,X k l*β l)/Real.sqrt φ*
    (if i=k then Real.sqrt φ else 0))+
    (∑ k : Fin d,(ξ/Real.sqrt (1-φ)*β k)*(Real.sqrt (1-φ)/ξ*X i k))=μ i-a
  have hp : (∑ k : Fin n,(μ k-a-∑ l,X k l*β l)/Real.sqrt φ*
      (if i=k then Real.sqrt φ else 0))=μ i-a-∑ l,X i l*β l := by
    simp [mul_ite,eq_comm]
    rw [div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hφ)]
  have hq : (∑ k : Fin d,(ξ/Real.sqrt (1-φ)*β k)*(Real.sqrt (1-φ)/ξ*X i k))=
      ∑ k,X i k*β k := by
    apply sum_congr rfl
    intro k _
    field_simp [hξ.ne',Real.sqrt_ne_zero'.mpr (sub_pos.mpr hφ1)]
  rw [hp,hq]
  ring

theorem ridgeTest_obs (X : Fin n→Fin d→ℝ) (φ ξ : ℝ) (μ : Vec n) (a : ℝ)
    (β : Fin d→ℝ) (hφ : 0<φ) (hφ1 : φ<1) (hξ : 0<ξ) (z : Vec n) :
    obs (augmented X φ ξ) (ridgeTest X φ ξ μ a β) z=∑ i,(μ i-a)*z i := by
  unfold obs disc
  rw [sum_inner]
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_left,ridgeTest_inner X φ ξ μ a β hφ hφ1 hξ i,mul_comm]

/-- NEW: exact group-size constrained Gram–Schmidt Walk with an integer
    expected treated count has a finite-sample ridge variance bound with an
    unpenalized intercept. Applies to arbitrary fixed pivot orders, any
    covariates and any bounded integer-count fractional initialization. -/
theorem actual_fixed_size_ridge_variance
    (X : Fin n→Fin d→ℝ) (φ ξ : ℝ) (hφ : 0<φ) (hφ1 : φ<1) (hξ : 0<ξ)
    (hX : ∀ i,∑ j,(X i j)^2≤ξ^2)
    (z : Vec n) (hz : bounded z) (hc : integerCount z)
    (μ : Vec n) (a : ℝ) (β : Fin d→ℝ) :
    expect (augmented X φ ξ) (fun w=>(∑ i, μ i*(w i-z i))^2) n z none ≤
      (4-2*φ)*((∑ i,(μ i-a-∑ k,X i k*β k)^2)/φ+ξ^2/(1-φ)*(∑ k,(β k)^2)) := by
  let b := augmented X φ ξ
  let v := ridgeTest X φ ξ μ a β
  have he := actual_balanced_covariance_norm b (4-2*φ) (by linarith)
    (augmented_diff_sq X φ ξ hφ.le hφ1.le hξ hX) v z hz hc
  have hcongr : expect b (fun w=>(∑ i, μ i*(w i-z i))^2) n z none =
      expect b (fun w=>(obs b v w-obs b v z)^2) n z none := by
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

end
end SpielmanGSWBalanced
#print axioms SpielmanGSWBalanced.augmented_diff_sq
#print axioms SpielmanGSWBalanced.actual_fixed_size_ridge_variance
