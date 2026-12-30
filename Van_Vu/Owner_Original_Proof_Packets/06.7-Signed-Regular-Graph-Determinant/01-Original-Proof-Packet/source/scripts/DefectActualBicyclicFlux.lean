import scripts.DefectActualStarBoundaryFlux
import scripts.BicyclicBallRadiusBridge
import LocalLaw.FourPathPatternProbability
/-! Source-linked actual common-event flux. The source's own bicyclic
first-moment bound gains a factor O(R/N) across the real star involution. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarBoundaryFlux
open Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualBicyclicFlux
variable {N d j : ℕ}
def good (R : ℕ) (g : RegularGraph N d) : Prop :=
  ∀ o,LocalLaw.graphBallExcess g.val o R≤1

theorem compact_repair (R : ℕ) (g : RegularGraph N d) :
    ∃ W : Finset (Fin N), W.card≤4*R+1 ∧ (¬good R g → ∀ h : RegularGraph N d,good R h →
      ∃ x∈W,∃ y∈W,g.val.Adj x y ∧ ¬h.val.Adj x y) := by
  classical
  by_cases hg : good R g
  · exact ⟨∅,by simp,fun hn=>(hn hg).elim⟩
  · obtain ⟨o,ho⟩ : ∃ o,2≤LocalLaw.graphBallExcess g.val o R := by
      simpa only [good,not_forall,not_le] using hg
    obtain ⟨n,H,f,hn,_,_,_,hsub,_,_,hretain⟩:=
      LocalLaw.RadiusReview.ball_bicyclic_pattern_retained g.val o R ho
    refine ⟨Finset.univ.map f,by simpa only [Finset.card_map,Finset.card_univ,Fintype.card_fin] using hn,?_⟩
    intro _ h hh
    by_contra! hsame
    have hkeep : H.map f ≤ h.val := by
      intro x y hxy
      obtain ⟨i,k,hik,hi,hk⟩:=(SimpleGraph.map_adj f H x y).mp hxy
      exact hsame x (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
        y (Finset.mem_map.mpr ⟨k,Finset.mem_univ _,hk⟩) (hsub hxy)
    exact (by have h1:=hh o;have h2:=hretain h.val hkeep;omega : False)

theorem actual_compact_flux (R : ℕ) (q : Raw N d j→Prop) (hN : 0<N) (hd : 0<d) :
    (𝔼 s : AcceptedSpace N d j,if good R (graphS s) ∧ ¬good R (graphS (starEquiv q s))
      then (1:ℝ) else 0) ≤
      (((j+d*j:ℕ):ℝ)*((4*R+1:ℕ):ℝ)/(N:ℝ))*
        (𝔼 g : RegularGraph N d,if ¬good R g then (1:ℝ) else 0) := by
  choose W hW hr using compact_repair (N:=N) (d:=d) R
  exact actual_star_flux (good R) q W _ hN hd (fun g _=>hW g) (fun g t hg hnew=>hr g hg _ hnew)

theorem source_mass (R : ℕ) :
    (𝔼 g : RegularGraph N d,if ¬good R g then (1:ℝ) else 0)=
      LocalLaw.eventMass (LocalLaw.RegularGraph.weight (N:=N) (d:=d))
        (fun g=>∃ o,2≤LocalLaw.graphBallExcess g.graph o R) := by
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_div]
  unfold LocalLaw.eventMass
  apply Finset.sum_congr rfl
  intro g _
  by_cases h : good R g
  · have hn : ¬∃ o,2≤LocalLaw.graphBallExcess g.val o R := by rintro ⟨o,ho⟩;have hi:=h o;omega
    simp [h,LocalLaw.RegularGraph.graph,hn]
  · have hy : ∃ o,2≤LocalLaw.graphBallExcess g.val o R := by simpa only [good,not_forall,not_le] using h
    simp [h,LocalLaw.RegularGraph.graph,hy,LocalLaw.RegularGraph.weight,LocalLaw.finiteUniformWeight]
    exact Fintype.card_congr (Equiv.refl _)

theorem actual_source_flux_bound (R : ℕ) (q : Raw N d j→Prop) (hN : 0<N) (hd : 2≤d)
    (hbudget : 2*(4*R+2)*LocalLaw.RegularGraph.patternSwitchSlack d (4*R+2)≤N*d) :
    (𝔼 s : AcceptedSpace N d j,if good R (graphS s) ∧ ¬good R (graphS (starEquiv q s))
      then (1:ℝ) else 0) ≤
      (((j+d*j:ℕ):ℝ)*((4*R+1:ℕ):ℝ)/(N:ℝ))*
        ((((R+1)^4*(4*R+2)^3:ℕ):ℝ)*
        (2*((((d^d:ℕ):ℝ)^8))*(((d-1:ℕ):ℝ)^(4*R+1))/(N:ℝ))) := by
  have h:=actual_compact_flux R q hN (by omega)
  rw [source_mass] at h
  exact h.trans (mul_le_mul_of_nonneg_left (LocalLaw.RegularGraph.ball_excess_two_mass_bound R hN hd hbudget)
    (by positivity))

#print axioms compact_repair
#print axioms source_mass
#print axioms actual_source_flux_bound
end Vu.DefectActualBicyclicFlux
