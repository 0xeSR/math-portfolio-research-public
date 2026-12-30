import scripts.DefectActualChartPhaseTransport
/-! Deleted-entry truncation can be chosen before choosing a completion.
All charts then use precisely the same observable. Passing between each
chart's own guard and the source event costs only its genuine rejection
mass, not the square root of that mass or an inverse-determinant tail. -/
noncomputable section
open LocalLaw Filter
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualThreeCompletions Vu.DefectActualOrdinaryRejection
 Vu.DefectActualDeletedPairComparison Vu.DefectActualBicyclicFlux Vu.DefectActualTwoSidedStarBudget
 Vu.DefectActualLocalStarScale Vu.DefectActualChartPhaseTransport
namespace Vu.DefectActualClippedChartGuards
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def clip (t:ℝ) (z:ℂ):ℂ:=if ‖z‖≤t then z else 0
theorem clip_cap (t:ℝ) (ht:0≤t) (z:ℂ):‖clip t z‖≤t:=by unfold clip;split <;> simp_all
theorem clip_eq (t:ℝ) (z:ℂ) (h:‖z‖≤t):clip t z=z:=if_pos h
theorem oriented_mass (b:Bool) (q:Proposal N d→Prop) (P:Graph N d→Prop):
  mass (fun s:Proposal N d=>P (graphOf s) ∧ ¬active b q s)=mass (fun s:Proposal N d=>P (graphOf s) ∧ ¬guard q s):=by
  unfold mass;apply Fintype.expect_equiv (chartEquiv b)
  intro s
  have hc:(chartEquiv b) s=chart b s:=rfl
  simp only [hc,chart_graph,active]
  by_cases h:P (graphOf s) ∧ ¬guard q (chart b s)
  · simp only [if_pos h]
  · simp only [if_neg h]
theorem active_subset (b:Bool) (R r:ℕ) (P:Graph N d→Prop) (s:Proposal N d) (h:active b (admiss R r P) s):
  good R (graphOf s) ∧ P (graphOf s):=by
  have hh:=h.2.1
  change good R (graphOf (chart b s)) ∧ P (graphOf (chart b s)) ∧ _ at hh
  rw [chart_graph] at hh;exact ⟨hh.1,hh.2.1⟩
theorem mass_to_cost {A:Type*} [Fintype A] (P Q:A→Prop) (f:A→ℂ) (M:ℝ) (h:∀i,P i→Q i) (_hm:0≤M)
  (hc:∀i,Q i→‖f i‖≤M):
  ‖(𝔼 i:A,(if Q i then f i else 0))-(𝔼 i:A,(if P i then f i else 0))‖≤M*mass (fun i=>Q i ∧ ¬P i):=by
  rw [←Finset.expect_sub_distrib,mass,Finset.mul_expect]
  apply (RCLike.norm_expect_le (K:=ℝ)).trans;apply Finset.expect_le_expect;intro i _
  by_cases hp:P i
  · simp [hp,h i hp]
  · by_cases hq:Q i
    · simpa [hq,hp] using hc i hq
    · simp [hq,hp]
def masked {A:Type*} [Fintype A] (p:A→Prop) (f:A→ℂ):ℂ:=𝔼 i:A,if p i then f i else 0
def Ω (R:ℕ) (P:Graph N d→Prop) (G:Graph N d):Prop:=good R G ∧ P G
def β₀ (R:ℕ) (γ η:ℝ) (P:Graph N d→Prop):ℝ:=
    2*mass (fun g:Graph N d=>good R g ∧ ¬P g)+2*Vu.DefectActualCommonStarScale.bad N d 1 γ η+
      Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True)
theorem penalty (b:Bool) (R:ℕ) (γ η:ℝ) (hN:0<N) (hd:0<d) (P:Graph N d→Prop):
    let q:=admiss R (radius d γ η) P
    mass (fun s:Proposal N d=>Ω R P (graphOf s) ∧ ¬active b q s)≤β₀ R γ η P:=by
  intro q
  apply (oriented_mass b q (Ω R P)).le.trans
  exact actual_rejection R γ η hN hd P (fun G _=>Ω R P G) (fun G _ h=>h.1)
theorem actual (b:Bool) (R:ℕ) (γ η M:ℝ) (hN:0<N) (hd:0<d) (P:Graph N d→Prop) (f:Proposal N d→ℂ) (hm:0≤M)
    (hc:∀s,Ω R P (graphOf s)→‖f s‖≤M):
  let q:=admiss R (radius d γ η) P
  ‖masked (fun s=>Ω R P (graphOf s)) f-masked (active b q) f‖≤M*β₀ R γ η P:=by
  intro q
  have hh:=mass_to_cost (active b q) (fun s=>Ω R P (graphOf s)) f M (active_subset b R (radius d γ η) P) hm hc
  exact hh.trans (mul_le_mul_of_nonneg_left (penalty b R γ η hN hd P) hm)
#print axioms oriented_mass
#print axioms penalty
#print axioms actual
end Vu.DefectActualClippedChartGuards
