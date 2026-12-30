import SpielmanConeProbability
import Mathlib.Tactic
open Matrix Set MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal Topology
namespace SmoothedGaussian
namespace ConeBoundary

lemma orthant_solid (n : ℕ) : (interior (orthant n)).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin n => (1:ℝ)),positive_interior _ (fun _ => by norm_num)⟩

lemma orthant_pointed (n : ℕ) (x : Vec n) (hx : x∈orthant n) (hnx : -x∈orthant n) : x=0 := by
  ext i
  have hh := hx i
  have hg := hnx i
  change 0≤x i at hh
  change 0≤-x i at hg
  change x i=0
  linarith

/-- No constants in the first printed conjecture can bound the orthant family.
The mean is zero and both dimensions may be taken as large as desired. -/
theorem no_uniform_cone_tail :
    ¬ ∃ (n₀ m₀ : ℕ) (σ₀ c k₁ k₂ k₃ : ℝ), 0<σ₀ ∧ 0<c ∧ 0<k₃ ∧
      ∀ n : ℕ, n₀≤n+2 → m₀≤n+2 → ∀ σ : ℝ, 0<σ → σ≤σ₀ →
        ∀ ε : ℝ, 0<ε →
        (isotropic (ι:=Fin (n+2) × Fin (n+2)) (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0)).real (printedEvent (n+2) ε) ≤
          c*(n+2:ℝ)^k₁*(n+2:ℝ)^k₂*(ε/σ)^k₃ := by
  rintro ⟨n₀,m₀,σ₀,c,k₁,k₂,k₃,hσ,hc,hk,h⟩
  let n := max n₀ m₀
  let σ := σ₀/2
  have hσp : 0<σ := by dsimp [σ]; positivity
  have h1 : n₀≤n+2 := (le_max_left n₀ m₀).trans (Nat.le_add_right _ _)
  have h2 : m₀≤n+2 := (le_max_right n₀ m₀).trans (Nat.le_add_right _ _)
  have hσle : σ≤σ₀ := by dsimp [σ]; linarith
  apply no_printed_cone_tail n σ hσp
  refine ⟨c*(n+2:ℝ)^k₁*(n+2:ℝ)^k₂,k₃,?_,hk,?_⟩
  · positivity
  · exact h n h1 h2 σ hσp hσle
#print axioms no_uniform_cone_tail
end ConeBoundary
end SmoothedGaussian
