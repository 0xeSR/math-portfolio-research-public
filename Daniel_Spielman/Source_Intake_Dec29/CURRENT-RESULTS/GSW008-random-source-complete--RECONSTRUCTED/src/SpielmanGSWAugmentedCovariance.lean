import SpielmanGSWCovarianceGeneral
import SpielmanGSWSignAverages
open Finset Submodule
open scoped InnerProductSpace
namespace SpielmanGSWGeneral
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n d : ℕ}

lemma expect_add (b : Fin n → E) (f g : Vec n→ℝ)
    (k : ℕ) (z : Vec n) (old : Option (Fin n)) :
    expect b (fun w=>f w+g w) k z old=expect b f k z old+expect b g k z old := by
  induction k generalizing z old with
  | zero => rfl
  | succ k ih =>
    by_cases h : (alive z).Nonempty
    · rw [expect_unfold b _ k z old h,expect_unfold b f k z old h,expect_unfold b g k z old h]
      rw [ih,ih]
      ring
    · simp [expect,h]

lemma expect_const_mul (b : Fin n → E) (f : Vec n→ℝ) (c : ℝ)
    (k : ℕ) (z : Vec n) (old : Option (Fin n)) :
    expect b (fun w=>c*f w) k z old=c*expect b f k z old := by
  induction k generalizing z old with
  | zero => rfl
  | succ k ih =>
    by_cases h : (alive z).Nonempty
    · rw [expect_unfold b _ k z old h,expect_unfold b f k z old h]
      rw [ih,ih]
      ring
    · simp [expect,h]

lemma expect_zero (b : Fin n → E) (k : ℕ) (z : Vec n) (old : Option (Fin n)) :
    expect b (fun _=>0) k z old=0 := by
  have he := expect_const_mul b (fun _=>1) 0 k z old
  simpa using he

lemma expect_sum (b : Fin n → E) {ι : Type*} (S : Finset ι) (f : ι→Vec n→ℝ)
    (k : ℕ) (z : Vec n) (old : Option (Fin n)) :
    expect b (fun w=>∑ i∈S,f i w) k z old=∑ i∈S,expect b (f i) k z old := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [expect_zero]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    rw [expect_add,ih]

def covariance (b : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => expect b (fun z=>z i*z j) n (fun _=>0) none

lemma covariance_diag (b : Fin n → E) (i : Fin n) : covariance b i i=1 := by
  unfold covariance
  refine expect_terminal_identity b (fun z : Vec n => z i*z i) 1 ?_ n (fun _=>0) none ?_ ?_
  · intro z hz
    change z i*z i=1
    rw [← pow_two,← sq_abs,hz i] <;> norm_num
  · intro j
    norm_num
  · simpa using Finset.card_le_univ (alive (fun _ : Fin n => (0:ℝ)))

lemma covariance_qform (b : Fin n → E) (μ : Fin n→ℝ) :
    qform (covariance b) μ =
      expect b (fun z=>(∑ i, μ i*z i)^2) n (fun _=>0) none := by
  have he : (fun z : Vec n => (∑ i, μ i*z i)^2) =
      (fun z=>∑ i : Fin n, ∑ j : Fin n, μ i*μ j*(z i*z j)) := by
    funext z
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he,expect_sum]
  simp_rw [expect_sum,expect_const_mul]
  unfold qform covariance
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

abbrev AugSpace (n d : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin d)

/-- Actual augmented covariates; ξ is a positive bound on row norms, and
the design supplies ξ equal to the maximum row norm. -/
def augmented (X : Fin n→Fin d→ℝ) (φ ξ : ℝ) (i : Fin n) : AugSpace n d :=
  WithLp.toLp 2 (fun j => Sum.elim
    (fun k => if i=k then Real.sqrt φ else 0)
    (fun k => Real.sqrt (1-φ)/ξ * X i k) j)

lemma augmented_norm_sq (X : Fin n→Fin d→ℝ) (φ ξ : ℝ) (i : Fin n)
    (hφ : 0≤φ) (hφ1 : φ≤1) :
    ‖augmented X φ ξ i‖^2 = φ+(1-φ)/ξ^2*(∑ j, (X i j)^2) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [augmented,WithLp.ofLp_toLp,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  have ha : (∑ k : Fin n, (if i=k then Real.sqrt φ else 0)^2) = φ := by
    simp only [ite_pow,zero_pow (by norm_num : 2≠0),Real.sq_sqrt hφ]
    simp [eq_comm]
  rw [ha]
  simp only [mul_pow,div_pow,Real.sq_sqrt (sub_nonneg.mpr hφ1)]
  rw [Finset.mul_sum]

lemma augmented_norm_le (X : Fin n→Fin d→ℝ) (φ ξ : ℝ)
    (hφ : 0≤φ) (hφ1 : φ≤1) (hξ : 0<ξ)
    (hX : ∀ i, ∑ j, (X i j)^2≤ξ^2) :
    ∀ i, ‖augmented X φ ξ i‖≤1 := by
  intro i
  have he := augmented_norm_sq X φ ξ i hφ hφ1
  have hm := mul_le_mul_of_nonneg_left (hX i) (div_nonneg (sub_nonneg.mpr hφ1) (sq_nonneg ξ))
  have hval : (1-φ)/ξ^2*ξ^2=1-φ := by field_simp [hξ.ne']
  rw [hval] at hm
  nlinarith [norm_nonneg (augmented X φ ξ i)]

def privateTest (μ : Fin n→ℝ) (φ : ℝ) : AugSpace n d :=
  WithLp.toLp 2 (fun j=>Sum.elim (fun i=>μ i/Real.sqrt φ) (fun _=>0) j)

lemma privateTest_norm_sq (μ : Fin n→ℝ) (φ : ℝ) (hφ : 0<φ) :
    ‖(privateTest μ φ : AugSpace n d)‖^2=(∑ i, μ i^2)/φ := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [privateTest,Fintype.sum_sum_type,div_pow,Real.sq_sqrt hφ.le,Finset.sum_div]

lemma augmented_private_inner (X : Fin n→Fin d→ℝ) (φ ξ : ℝ) (μ : Fin n→ℝ)
    (hφ : 0<φ) (i : Fin n) :
    ⟪augmented X φ ξ i,privateTest μ φ⟫_ℝ=μ i := by
  rw [PiLp.inner_apply,Fintype.sum_sum_type]
  change (∑ k : Fin n, (μ k/Real.sqrt φ)*(if i=k then Real.sqrt φ else 0)) +
      (∑ k : Fin d, (0:ℝ)*(Real.sqrt (1-φ)/ξ*X i k))=μ i
  simp [mul_ite,eq_comm]
  rw [div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hφ)]

lemma obs_private (X : Fin n→Fin d→ℝ) (φ ξ : ℝ) (μ : Fin n→ℝ)
    (hφ : 0<φ) (z : Vec n) :
    obs (augmented X φ ξ) (privateTest μ φ) z=∑ i, μ i*z i := by
  unfold obs disc
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [real_inner_smul_left,augmented_private_inner X φ ξ μ hφ i,mul_comm]

/-- The actual arbitrary-dimensional GSW assignment covariance has diagonal
1 and operator bound 1/φ by the proved walk potential, not an assumed
concentration theorem. -/
theorem actual_assignment_covariance (X : Fin n→Fin d→ℝ) (φ ξ : ℝ)
    (hφ : 0<φ) (hφ1 : φ≤1) (hξ : 0<ξ)
    (hX : ∀ i, ∑ j, (X i j)^2≤ξ^2) :
    (∀ i, covariance (augmented X φ ξ) i i=1) ∧
    (∀ μ : Fin n→ℝ, qform (covariance (augmented X φ ξ)) μ≤(∑ i, μ i^2)/φ) := by
  refine ⟨covariance_diag _,?_⟩
  intro μ
  rw [covariance_qform]
  have h := actual_gsw_covariance (augmented X φ ξ)
    (augmented_norm_le X φ ξ hφ.le hφ1 hξ hX) (privateTest μ φ)
  simp_rw [obs_private X φ ξ μ hφ,privateTest_norm_sq μ φ hφ] at h
  exact h

#print axioms covariance_diag
#print axioms covariance_qform
#print axioms actual_assignment_covariance
end
end SpielmanGSWGeneral
