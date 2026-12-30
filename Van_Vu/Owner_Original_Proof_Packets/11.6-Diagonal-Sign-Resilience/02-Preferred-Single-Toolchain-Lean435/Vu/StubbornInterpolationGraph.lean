module

public import Vu.StubbornBasisCounting
public import Vu.StubbornInterpolationCount
public import Mathlib.Data.Nat.Log
@[expose] public section

/-! Connect exact balanced interpolation counting to the graph incidence
count. The only remaining combinatorial assumption here is the separate
CompressionScheme construction. -/
namespace Vu.StubbornInterpolationGraph

open Module Finset
open scoped BigOperators
open Vu.StubbornProjectionExistence
open Vu.StubbornInterpolationCount
noncomputable section

variable {r d : ℕ}

/-- Evaluate a row coefficient vector at an ordered coordinate basis. -/
def basisEval (W : Fin r → Fin r → ℝ) : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
  (LinearMap.pi (fun i => Module.Dual.eval ℝ (Fin r → ℝ) (W i))).comp
    (coordDualEquiv (K := ℝ) (n := r)).toLinearMap

theorem basisEval_apply (W : Fin r → Fin r → ℝ) (b : Fin r → ℝ) (i : Fin r) :
    basisEval W b i = ∑ j, b j * W i j := by
  simp [basisEval, coordDualEquiv_apply]

theorem basisEval_injective (W : Fin r → Fin r → ℝ) (hW : LinearIndependent ℝ W) :
    Function.Injective (basisEval W) := by
  intro b c h
  have hSpan : Submodule.span ℝ (Set.range W) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hW]
    simp
  let f : Module.Dual ℝ (Fin r → ℝ) := coordDualEquiv b - coordDualEquiv c
  have hsub : Submodule.span ℝ (Set.range W) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change W i ∈ LinearMap.ker f
    rw [LinearMap.mem_ker]
    change coordDualEquiv b (W i) - coordDualEquiv c (W i) = 0
    rw [coordDualEquiv_apply, coordDualEquiv_apply, ← basisEval_apply, ← basisEval_apply]
    exact sub_eq_zero.mpr (congrFun h i)
  have hf : f = 0 := by
    apply LinearMap.ext
    intro x
    have hx : x ∈ Submodule.span ℝ (Set.range W) := by rw [hSpan]; trivial
    exact LinearMap.mem_ker.mp (hsub hx)
  exact (coordDualEquiv (K := ℝ) (n := r)).injective (sub_eq_zero.mp hf)

def basisEvalEquiv (W : Fin r → Fin r → ℝ) (hW : LinearIndependent ℝ W) :
    (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) :=
  LinearEquiv.ofInjectiveEndo (basisEval W) (basisEval_injective W hW)

def initialState (W : Fin r → Fin r → ℝ) (hW : LinearIndependent ℝ W) : RowState r r where
  space := ⊤
  rank_le := by simp [finrank_top]
  rowMap := (basisEvalEquiv W hW).symm.toLinearMap
  rowEmbed := (basisEvalEquiv W hW).toLinearMap
  rowEmbed_range := LinearMap.range_eq_top.mpr (basisEvalEquiv W hW).surjective
  rowMap_embed := LinearMap.ext (basisEvalEquiv W hW).symm_apply_apply

/-- Coefficient vector of one output row of a linear graph map. -/
def rowCoeff (g : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (j : Fin d) : Fin r → ℝ :=
  (coordDualEquiv (K := ℝ) (n := r)).symm ((LinearMap.proj j).comp g)

theorem rowCoeff_apply (g : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (j : Fin d)
    (x : Fin r → ℝ) :
    ∑ i, rowCoeff g j i * x i = g x j := by
  rw [← coordDualEquiv_apply]
  simp [rowCoeff]

def transposedOutput (W : Fin r → Fin r → ℝ)
    (g : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) : Fin d → Fin r → ℝ :=
  fun j i => g (W i) j

theorem rowMap_transposedOutput (W : Fin r → Fin r → ℝ) (hW : LinearIndependent ℝ W)
    (g : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (j : Fin d) :
    (initialState W hW).rowMap (transposedOutput W g j) = rowCoeff g j := by
  have h : basisEvalEquiv W hW (rowCoeff g j) = transposedOutput W g j := by
    funext i
    change basisEval W (rowCoeff g j) i = g (W i) j
    rw [basisEval_apply, rowCoeff_apply]
  change (basisEvalEquiv W hW).symm (transposedOutput W g j) = rowCoeff g j
  rw [← h, LinearEquiv.symm_apply_apply]

theorem transposedOutput_mem_validArrays
    (W : Fin r → Fin r → ℝ) (hW : LinearIndependent ℝ W)
    (g : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (S : Finset (Fin r → ℝ)) (u : ℕ)
    (hWout : ∀ i j, g (W i) j = -1 ∨ g (W i) j = 1)
    (hSin : ∀ x ∈ S, ∀ i, x i = -1 ∨ x i = 1)
    (hSout : ∀ x ∈ S, ∀ j, g x j = -1 ∨ g x j = 1)
    (hDense : 2^(r-u) ≤ S.card) :
    transposedOutput W g ∈ validArrays (initialState W hW) d (3*u) := by
  apply (mem_validArrays _ _ _).mpr
  constructor
  · intro j
    apply (mem_rowAlphabet _ _).mpr
    exact ⟨(mem_signVectors _).mpr (fun i => hWout i j), by trivial⟩
  · have hsub : S ⊆ goodInputs (initialState W hW) (transposedOutput W g) := by
      intro x hx
      apply (mem_goodInputs _ _ _).mpr
      refine ⟨(mem_signVectors x).mpr (hSin x hx), ?_⟩
      intro j
      unfold isSignOutput
      rw [rowMap_transposedOutput, rowCoeff_apply]
      exact hSout x hx j
    have hcard := hDense.trans (Finset.card_le_card hsub)
    have hpow : 2^(3*r) ≤ 2^(3*u) * (2^(r-u))^3 := by
      rw [← pow_mul, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      omega
    exact hpow.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard _))

def transposeRows (Y : Fin d → Fin r → ℝ) : Fin r → Fin d → ℝ :=
  fun i j => Y j i

def allowedOutput (d u : ℕ) (W : Fin r → Fin r → ℝ) : Finset (Fin r → Fin d → ℝ) := by
  classical
  exact if hW : LinearIndependent ℝ W then
    (validArrays (initialState W hW) d (3*u)).image transposeRows
  else ∅

def interpExponent (r d u K A l : ℕ) : ℕ :=
  r+d+(r*(3*u))/2+A*d*(3*u+3)+(2*K+1)*d*l

theorem allowedOutput_card_bound {K A : ℕ} (scheme : CompressionScheme r K)
    (hKA : 3*K ≤ 2*A) (d u l : ℕ) (hl : d ≤ 2^l)
    (W : Fin r → Fin r → ℝ) :
    (allowedOutput d u W).card ≤ 2^(interpExponent r d u K A l) := by
  classical
  unfold allowedOutput
  split
  · rename_i hW
    exact Finset.card_image_le.trans
      (initial_interpolation_count scheme hKA (initialState W hW) d (3*u) l hl)
  · simp

theorem output_mem_allowedOutput
    (W : Fin r → Fin r → ℝ) (hW : LinearIndependent ℝ W)
    (g : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (S : Finset (Fin r → ℝ)) (u : ℕ)
    (hWout : ∀ i j, g (W i) j = -1 ∨ g (W i) j = 1)
    (hSin : ∀ x ∈ S, ∀ i, x i = -1 ∨ x i = 1)
    (hSout : ∀ x ∈ S, ∀ j, g x j = -1 ∨ g x j = 1)
    (hDense : 2^(r-u) ≤ S.card) :
    (fun i => g (W i)) ∈ allowedOutput d u W := by
  classical
  unfold allowedOutput
  rw [dif_pos hW]
  exact Finset.mem_image.mpr ⟨transposedOutput W g,
    transposedOutput_mem_validArrays W hW g S u hWout hSin hSout hDense, rfl⟩

/-- All dense sign graphs, with no assumption about a unique chosen basis.
This combines explicit compression recurrence and basis multiplicity. -/
theorem dense_sign_graph_entropy {K A : ℕ} (scheme : CompressionScheme r K)
    (hKA : 3*K ≤ 2*A)
    (graphs : Finset ((Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
    (S : ((Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) → Finset (Fin r → ℝ))
    (u l : ℕ) (hl : d ≤ 2^l)
    (hSin : ∀ g ∈ graphs, ∀ x ∈ S g, ∀ j, x j = -1 ∨ x j = 1)
    (hSout : ∀ g ∈ graphs, ∀ x ∈ S g, ∀ j, g x j = -1 ∨ g x j = 1)
    (hSpan : ∀ g ∈ graphs, Submodule.span ℝ (↑(S g) : Set (Fin r → ℝ)) = ⊤)
    (hDense : ∀ g ∈ graphs, 2^(r-u) ≤ (S g).card) :
    graphs.card ≤ 2^(r*(2*u+3)+interpExponent r d u K A l) := by
  have h := Vu.StubbornBasisCounting.dense_sign_graph_count graphs S (allowedOutput d u)
    u (2^(interpExponent r d u K A l)) hSin hSpan hDense
    (fun W _ => allowedOutput_card_bound scheme hKA d u l hl W)
    (fun g hg W hW => by
      obtain ⟨hWS,hWLI⟩ := (Vu.StubbornBasisCounting.mem_validOrderedBases (S g) W).mp hW
      exact output_mem_allowedOutput W hWLI g (S g) u
        (fun i j => hSout g hg (W i) (hWS i) j) (hSin g hg) (hSout g hg) (hDense g hg))
  simpa only [pow_add] using h

#print axioms basisEval_injective
#print axioms transposedOutput_mem_validArrays
#print axioms allowedOutput_card_bound
#print axioms dense_sign_graph_entropy

end
end Vu.StubbornInterpolationGraph
