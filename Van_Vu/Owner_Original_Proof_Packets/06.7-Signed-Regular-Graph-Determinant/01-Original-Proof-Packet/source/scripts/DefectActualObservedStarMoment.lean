import scripts.DefectActualStarMomentTransport
import scripts.DefectActualOriginalLinearMoment
/-! The original, unswitched root-neighbor Green moment. All local
postselection is paid with its actual two-sided switch loss. The
deterministically truncated observable is indexed by the old rooted
graph and neighbor order only and is independent of all remote marks. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarBoundaryFlux Vu.DefectActualCommonStarGeometry
  Vu.DefectActualTwoSidedStarBudget Vu.DefectActualStarMomentTransport Vu.DefectActualNativeFlipScore
  Vu.DefectActualFirstRootAverage Vu.DefectActualCommonStarScale Vu.DefectActualLocalStarScale
  Vu.DefectActualTransformedCovariance Vu.DefectActualBicyclicFlux Vu.DefectActualEdgeResolventMoments
namespace Vu.DefectActualObservedStarMoment
variable {N d j n:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem nonempty_chart (G:Graph N d) (hN:0<N) (hd:0<d):Nonempty (Coordinates G j):=
  Fintype.card_pos_iff.mp (by rw [coordinates_cardinality];positivity)
theorem graph_mass (hN:0<N) (hd:0<d) (P:Graph N d→Prop):
    mass (fun s:AcceptedSpace N d j=>P (graphS s))=mass P:=by
  unfold mass
  rw [chart_law_R]
  apply Finset.expect_congr rfl;intro G _
  haveI:=nonempty_chart (j:=j) G hN hd
  change (𝔼 _:Coordinates G j,if P G then (1:ℝ) else 0)=_
  rw [Fintype.expect_const]
def starT (E:Fin n≃Fin j×Fin d) (η:ℝ) (i k:Fin n) (s:AcceptedSpace N d j):ℂ:=
   let t:=actualChart N d j s
   transformed t.1 η (Vu.DefectUniformGraphEndpoint.cavityU d η) true true (t.2.2.2 (E i).1 (E i).2) (t.2.2.2 (E k).1 (E k).2)
theorem starT_state (E:Fin n≃Fin j×Fin d) (η:ℝ) (i k:Fin n) (G:Graph N d) (t:Coordinates G j):
    starT E η i k (state G t)=transformed G η (Vu.DefectUniformGraphEndpoint.cavityU d η) true true
        (t.2.2 (E i).1 (E i).2) (t.2.2 (E k).1 (E k).2):=by
  unfold starT state;rw [Equiv.apply_symm_apply]
theorem actual (E:Fin n≃Fin j×Fin d) (R:ℕ) (γ η:ℝ) (hη:0<η) (hN:0<N) (hd:0<d)
    (P:Graph N d→Prop) (i k:Fin n) (hik:i≠k):
    let r:=radius d γ η
    let F:=fun G:Graph N d=>good R G ∧ P G
    let z:=(η:ℂ)*Complex.I
    let Z:=(1+(Vu.DefectUniformGraphEndpoint.cavityU d η)^2)^2
    (𝔼 G:Graph N d,𝔼 t:Coordinates G j,if good R G then trunc (observe (state G t).val z (E i) (E k)) else 0)≤
      2*(𝔼 G:Graph N d,if F G then (𝔼 t:Coordinates G j,fullScore G E η r i k t) else 0)+
      2*(𝔼 G:Graph N d,if F G then Z*((signal G η).im/((N:ℝ)*η)) else 0)+
      (2*mass (fun G:Graph N d=>good R G ∧ ¬P G)+2*bad N d j γ η+Vu.DefectActualBicyclicFluxLimit.flux N d j R (fun _=>True)):=by
  intro r F z Z
  let Y:=fun s:AcceptedSpace N d j=>observe s.val z (E i) (E k)
  let T:=starT (N:=N) E η i k
  let e:=starEquiv (fun _:Raw N d j=>True)
  let L:=localOK (N:=N) (d:=d) (j:=j) γ η
  have ht:=Vu.DefectActualStarMomentTransport.actual R γ η P Y T
  dsimp only at ht
  rw [graph_mass hN hd (fun G=>good R G ∧ ¬P G)] at ht
  rw [chart_law_R (fun s=>if good R (graphS s) then trunc (Y s) else 0)] at ht
  have drow(G:Graph N d)(t:Coordinates G j):
      (if good R G ∧ P G ∧ L (state G t) then ‖Y (e (state G t))-T (state G t)‖^2 else 0)=
        (if F G then fullScore G E η r i k t else 0):=by
    have loc:L (state G t)↔localAt G t r:=by unfold L localOK state;rw [Equiv.apply_symm_apply];rfl
    rw [score_eq G t E r η i k]
    by_cases hf:F G
    · rw [if_pos hf]
      by_cases hl:localAt G t r
      · rw [if_pos hl,if_pos ⟨hf.1,hf.2,loc.mpr hl⟩,show T (state G t)=_ from starT_state E η i k G t];rfl
      · rw [if_neg hl,if_neg (show ¬(good R G ∧ P G ∧ L (state G t)) from fun h=>hl (loc.mp h.2.2))]
    · rw [if_neg hf,if_neg (show ¬(good R G ∧ P G ∧ L (state G t)) from fun h=>hf ⟨h.1,h.2.1⟩)]
  have D:(𝔼 s:AcceptedSpace N d j,if good R (graphS s) ∧ P (graphS s) ∧ L s then ‖Y (e s)-T s‖^2 else 0)=
      𝔼 G:Graph N d,if F G then (𝔼 t:Coordinates G j,fullScore G E η r i k t) else 0:=by
    rw [chart_law_R];apply Finset.expect_congr rfl;intro G _
    change (𝔼 t:Coordinates G j,if good R G ∧ P G ∧ L (state G t) then _ else 0)=_
    calc
      _=(𝔼 t:Coordinates G j,if F G then fullScore G E η r i k t else 0):=
        Finset.expect_congr rfl (fun t _=>drow G t)
      _=_:=by by_cases h:F G <;> simp only [h,if_true,if_false,Finset.expect_const_zero]
  have W:(𝔼 s:AcceptedSpace N d j,if good R (graphS s) ∧ P (graphS s) then ‖T s‖^2 else 0)=
      𝔼 G:Graph N d,if F G then Z*((signal G η).im/((N:ℝ)*η)) else 0:=by
    rw [chart_law_R];apply Finset.expect_congr rfl;intro G _
    change (𝔼 t:Coordinates G j,if F G then ‖starT E η i k (state G t)‖^2 else 0)=_
    by_cases h:F G
    · simp only [if_pos h,starT_state]
      exact Vu.DefectActualOriginalLinearMoment.chart G E η _ hη hN hd i k hik
    · simp only [if_neg h,Finset.expect_const_zero]
  rw [D,W] at ht;exact ht
#print axioms graph_mass
#print axioms actual
end Vu.DefectActualObservedStarMoment
