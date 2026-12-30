import SpielmanApproxEigen
import SpielmanDiagonalGapAlgebra
import SpielmanMinorWitness
import SpielmanDiagonalFiberProbability
import Mathlib.Tactic
open Matrix MeasureTheory Finset
open scoped InnerProductSpace NNReal ENNReal
namespace DiagonalGap

def perturb {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (d : W n) :
    Matrix (Fin n) (Fin n) ℝ := M + Matrix.diagonal (fun i => d i)

lemma perturb_hermitian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) (d : W n) :
    (perturb M d).IsHermitian := by
  unfold perturb
  exact hM.add (by ext i j; by_cases h : i=j <;> simp [Matrix.diagonal_apply,h,Ne.symm])

lemma applyMat_symmetric {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∀ u v, ⟪applyMat A u,v⟫_ℝ=⟪u,applyMat A v⟫_ℝ :=
  Matrix.isHermitian_iff_isSymmetric.mp hA

lemma perturbed_coord_action {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (d : W n) (i : Fin n)
    (t : ℝ) (u : W n) :
    applyMat (perturb M (d+t•basisVec i)) u =
      applyMat (perturb M d) u+(t*u i)•basisVec i := by
  ext j
  change (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) (perturb M (d+t•basisVec i)) u).ofLp j =
      (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) (perturb M d) u).ofLp j + (t*u i)*basisVec i j
  rw [Matrix.ofLp_toEuclideanCLM,Matrix.ofLp_toEuclideanCLM]
  simp only [perturb,Matrix.add_mulVec,Pi.add_apply,Matrix.mulVec_diagonal]
  change (M *ᵥ u.ofLp) j + (d j + t*basisVec i j)*u j =
      (M *ᵥ u.ofLp) j + d j*u j + (t*u i)*basisVec i j
  by_cases h : j=i
  · subst j
    ring
  · simp [basisVec,h]

lemma minor_coord_const {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (d : W (n+1))
    (i : Fin (n+1)) (t : ℝ) :
    minor (perturb M (d+t•basisVec i)) i = minor (perturb M d) i := by
  ext j k
  have hj : i.succAbove j ≠ i := Fin.succAbove_ne _ _
  by_cases h : j=k
  · subst k
    simp [minor,perturb,Matrix.diagonal_apply,basisVec,hj]
  · have hij : i.succAbove j≠i.succAbove k := fun he => h (Fin.succAbove_right_injective he)
    simp [minor,perturb,Matrix.diagonal_apply,hij]

def scalarWitness {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (d : W (n+1)) (i : Fin (n+1)) (nu eps : ℝ) : Set ℝ :=
  {t | ∃ (l : ℝ) (u : W (n+1)), ‖u‖=1 ∧ 1/(n+1:ℝ) ≤ |u i| ∧
     |l-nu|≤eps ∧ applyMat (perturb M (d+t•basisVec i)) u=l•u}

theorem scalar_witness_diameter {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hM : M.IsHermitian) (d : W (n+1)) (i : Fin (n+1)) (nu eps : ℝ) (heps : 0≤eps)
    (t : ℝ) (ht : t∈scalarWitness M d i nu eps) (s : ℝ) (hs : s∈scalarWitness M d i nu eps) :
    |t-s|≤2*eps*(n+1:ℝ)^2 := by
  obtain ⟨l,u,hu,hui,hl,heu⟩ := ht
  obtain ⟨k,w,hw,hwi,hk,hew⟩ := hs
  rw [perturbed_coord_action] at heu hew
  have he := diagonal_fiber_diameter (applyMat (perturb M d)) (applyMat_symmetric (perturb_hermitian M hM d))
    i u w t s l k nu eps (1/(n+1:ℝ)) (by positivity) heps hu hw hui hwi hl hk heu hew
  convert he using 1
  push_cast
  field_simp

#print axioms scalar_witness_diameter
end DiagonalGap
