import scripts.DefectActualBicyclicFlux
import LocalLaw.BadCenterCycleCounting
/-! The non-tree marked-root term is obtained from the actual simple-graph
first moment of non-tree centers. A marked edge is rooted at its tail;
an extra unit in the ball radius controls the head when required. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarWitness Vu.DefectActualStarBoundaryFlux
  Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualLocalStarFailure
variable {N d : ℕ}
theorem expected_centers (R K : ℕ) (hd : 3≤d) (hK : 2*R+1≤K) (hN : 0<N)
    (hbudget : 2*K*LocalLaw.RegularGraph.patternSwitchSlack d K≤N*d) :
    (𝔼 g : RegularGraph N d,((LocalLaw.nonTreeCenters g.val R).card:ℝ))≤
      ((2*(d+1)*(2*R+2)^2*(d-1)^(3*R+1):ℕ):ℝ) := by
  have he:=LocalLaw.RegularGraph.expected_badCenters_bound R K hd hK hN hbudget
  refine Eq.trans_le ?_ he
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro g _
  have hh : Fintype.card (RegularGraph N d)=Fintype.card (LocalLaw.RegularGraph N d):=
    Fintype.card_congr (Equiv.refl _)
  simp only [LocalLaw.RegularGraph.weight,LocalLaw.finiteUniformWeight,LocalLaw.RegularGraph.graph,hh]
  ring

theorem actual_local_failure (R K j : ℕ) (hd : 3≤d) (hK : 2*R+1≤K) (hN : 0<N)
    (hbudget : 2*K*LocalLaw.RegularGraph.patternSwitchSlack d K≤N*d) :
    (𝔼 g : RegularGraph N d,𝔼 t : Coordinates g j,
      if avoids g (LocalLaw.nonTreeCenters g.val R) t then (0:ℝ) else 1)≤
      ((j+d*j:ℕ):ℝ)*((2*(d+1)*(2*R+2)^2*(d-1)^(3*R+1):ℕ):ℝ)/(N:ℝ) := by
  have hh : (𝔼 g : RegularGraph N d,𝔼 t : Coordinates g j,
      if avoids g (LocalLaw.nonTreeCenters g.val R) t then (0:ℝ) else 1)≤
    𝔼 g : RegularGraph N d,(((j+d*j:ℕ):ℝ)/(N:ℝ))*((LocalLaw.nonTreeCenters g.val R).card:ℝ) := by
    apply Finset.expect_le_expect
    intro g _
    exact (witness_indicator g (LocalLaw.nonTreeCenters g.val R) j hN (by omega)).trans_eq (by ring)
  rw [←Finset.mul_expect] at hh
  refine hh.trans ?_
  calc
    _ ≤ (((j+d*j:ℕ):ℝ)/(N:ℝ))*((2*(d+1)*(2*R+2)^2*(d-1)^(3*R+1):ℕ):ℝ) :=
      mul_le_mul_of_nonneg_left (expected_centers R K hd hK hN hbudget) (by positivity)
    _ = _ :=by ring
#print axioms expected_centers
#print axioms actual_local_failure
end Vu.DefectActualLocalStarFailure
