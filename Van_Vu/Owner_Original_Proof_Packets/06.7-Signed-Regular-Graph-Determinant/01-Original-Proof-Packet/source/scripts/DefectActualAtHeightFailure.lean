import scripts.DefectActualSourceHYCap
import scripts.DefectActualTwoSidedStarBudget
import scripts.DefectActualTreeCavityNormalization
/-! The fixed-height source failure appearing in the actual marked
Ward estimates is bounded uniformly, not an additional graph-law
hypothesis. This consumes pinned actual SourceTheorem42. -/
noncomputable section
open Filter LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualBicyclicFlux Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization
namespace Vu.DefectActualAtHeightFailure
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
variable {N d:ℕ}
theorem exact_mass (P:Graph N d→Prop):Vu.DefectActualTwoSidedStarBudget.mass P=
    LocalLaw.eventMass (LocalLaw.RegularGraph.weight (N:=N) (d:=d)) P:=by
  unfold Vu.DefectActualTwoSidedStarBudget.mass LocalLaw.eventMass
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_div]
  apply Finset.sum_congr rfl;intro g _
  by_cases h:P g
  · simp only [if_pos h,LocalLaw.RegularGraph.weight,LocalLaw.finiteUniformWeight]
    exact congrArg (fun n:ℕ=>(1:ℝ)/(n:ℝ)) (Fintype.card_congr (Equiv.refl _))
  · simp only [if_neg h,zero_div]
theorem actual (d D:ℕ) (a b c β:ℝ) (hd:3≤d) (ha:12≤a) (hb:25*a≤b) (hc:0<c) (hc1:c<1)
    (hβ:0<β) (hβc:β≤c/32):
    ∀ᶠ N:ℕ in atTop,Nonempty (Graph N d)→∀η:ℝ,0<η→Real.log (N:ℝ)^b/(N:ℝ)≤(param d η).im→
      Vu.DefectActualTwoSidedStarBudget.mass (fun g:Graph N d=>good (logarithmicRadius (c/4) d N) g ∧
        ¬RealSourceLocalLawAt (by omega) a (logarithmicRadius β d N) (sourceUniformLawConstant d) (param d η) (g:LocalLaw.RegularGraph N d))≤
          2/(N:ℝ)^D:=by
  filter_upwards [Vu.DefectActualSourceHYCap.actual_HY_geometry d D a b c β hd ha hb hc hc1 hβ hβc] with N hN
  intro hg η hη hz
  rw [exact_mass]
  have hpos:0<(param d η).im:=by simpa [param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hη (factor_pos d hd)
  apply le_trans _ (hN hg)
  exact LocalLaw.eventMass_mono _ LocalLaw.RegularGraph.weight_nonnegative (fun g h=>⟨h.1,fun hs=>h.2 (hs (param d η) hpos hz)⟩)
#print axioms exact_mass
#print axioms actual
end Vu.DefectActualAtHeightFailure
