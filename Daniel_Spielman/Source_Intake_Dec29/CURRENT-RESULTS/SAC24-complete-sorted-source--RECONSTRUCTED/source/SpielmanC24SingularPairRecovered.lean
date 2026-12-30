import SpielmanC24SpectrumRecovered
open Matrix Finset
open scoped InnerProductSpace
namespace C24Recovered
open DiagonalGap
noncomputable section
def leftSing {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ)(a:Fin m):W m :=
  (gram_psd A).isHermitian.eigenvectorBasis a

def rightSing {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ)(a:Fin m):W n :=
  WithLp.toLp 2 (fun j => (Aᵀ *ᵥ (fun i => leftSing A a i)) j / singular A a)

theorem left_norm {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ)(a:Fin m):
    ‖leftSing A a‖=1 := (gram_psd A).isHermitian.eigenvectorBasis.orthonormal.1 a

lemma left_orth {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ)(a b:Fin m)(hab:a≠b):
    ⟪leftSing A a,leftSing A b⟫_ℝ=0 :=
  (gram_psd A).isHermitian.eigenvectorBasis.orthonormal.2 hab

lemma gram_eigen {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ)(a:Fin m):
    (A*Aᵀ) *ᵥ (fun i=>leftSing A a i) = fun i=> (singular A a)^2*leftSing A a i := by
  rw [singular_sq]
  simpa [gram, leftSing, Matrix.conjTranspose_apply, star_trivial] using
    (gram_psd A).isHermitian.mulVec_eigenvectorBasis a

lemma gram_dot {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ)(a b:Fin m):
    ((Aᵀ *ᵥ fun i=>leftSing A a i) ⬝ᵥ (Aᵀ *ᵥ fun i=>leftSing A b i)) =
    (singular A b)^2 * ((fun i=>leftSing A a i) ⬝ᵥ (fun i=>leftSing A b i)) := by
  rw [Matrix.mulVec_transpose A (fun i=>leftSing A a i), ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, gram_eigen]
  simp only [dotProduct, mul_left_comm, ←Finset.mul_sum]

lemma right_dot {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ)(a b:Fin m):
    ((fun i=>rightSing A a i) ⬝ᵥ (fun i=>rightSing A b i)) =
      ((singular A b)^2 *((fun i=>leftSing A a i) ⬝ᵥ (fun i=>leftSing A b i))) /
      (singular A a*singular A b) := by
  rw [←gram_dot]
  simp only [dotProduct,rightSing, WithLp.ofLp_toLp]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [div_mul_div_comm,div_eq_mul_inv]

lemma left_dot_self {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ)(a:Fin m):
    ((fun i=>leftSing A a i) ⬝ᵥ (fun i=>leftSing A a i))=1 := by
  simp only [dotProduct,←pow_two]
  rw [←EuclideanSpace.real_norm_sq_eq,left_norm,one_pow]

lemma right_norm {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ)(a:Fin m)(ha:0<singular A a):
    ‖rightSing A a‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq,one_pow]
  have h:=right_dot A a a
  rw [left_dot_self] at h
  simpa only [dotProduct,←pow_two, mul_one, pow_two, div_self (mul_ne_zero ha.ne' ha.ne')] using h

lemma right_orth {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ)(a b:Fin m)(hab:a≠b):
    ⟪rightSing A a,rightSing A b⟫_ℝ=0 := by
  have h:=right_dot A b a
  have hleft:((fun i=>leftSing A b i) ⬝ᵥ (fun i=>leftSing A a i))=0:=by
    have x:=left_orth A a b hab
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using x
  rw [hleft,mul_zero,zero_div] at h
  simpa [EuclideanSpace.inner_eq_star_dotProduct] using h

lemma pair_left {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ)(a:Fin m)(ha:0<singular A a)(i:Fin m):
    ∑ j,A i j*rightSing A a j=singular A a*leftSing A a i := by
  have h:=congrFun (gram_eigen A a) i
  rw [←Matrix.mulVec_mulVec] at h
  change (∑ j,A i j*(Aᵀ *ᵥ fun k=>leftSing A a k) j)=_ at h
  simp only [rightSing, WithLp.ofLp_toLp]
  simp_rw [←mul_div_assoc]
  rw [←sum_div,h]
  field_simp [ha.ne']

lemma pair_right {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ)(a:Fin m)(ha:0<singular A a)(j:Fin n):
    ∑ i,A i j*leftSing A a i=singular A a*rightSing A a j := by
  change (Aᵀ *ᵥ (fun i=>leftSing A a i)) j =
    singular A a * ((Aᵀ *ᵥ (fun i=>leftSing A a i)) j / singular A a)
  field_simp [ha.ne']
#print axioms right_norm
#print axioms right_orth
#print axioms pair_left
#print axioms pair_right
end
end C24Recovered
