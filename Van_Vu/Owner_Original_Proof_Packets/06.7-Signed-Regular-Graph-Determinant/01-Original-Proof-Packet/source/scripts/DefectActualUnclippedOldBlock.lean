import scripts.DefectActualMeanOldEdgeVariance
import scripts.DefectActualEnsembleFirstVariance
/-! Release the old-edge mark cap on the actual source-good graph.
The unconditioned exceptional edge costs the literal one-root geometry
mass rather than a square root, since every raw entry is bounded. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualPairedCompletion Vu.DefectActualPairedEntryCap
  Vu.DefectActualPhysicalForcingBudget Vu.DefectActualSourceDirectedCaps Vu.DefectActualGraphFirstVariance
  Vu.DefectActualNormalizedFirstVariance Vu.DefectActualEnsembleFirstVariance Vu.DefectActualSourceRescaling
  Vu.DefectActualTreeCavityNormalization Vu.DefectActualLiteralSourceCaps Vu.DefectActualHYMarkedDeletion
  Vu.DefectActualOldMarkedCavity Vu.DefectActualCappedEdgeMoment Vu.DefectKestenMcKayCavityGlue
  Vu.DefectActualBicyclicFlux Vu.DefectActualManyEdgeCompletion Vu.DefectActualLocalStarScale
namespace Vu.DefectActualUnclippedOldBlock
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def cost (G:Graph N d) (η:ℝ) (i j:I 1) (e:OrientedEdge G):ℝ:=
  ‖(old G (edgeSite e) η-K₀ (center d η) (g d η):Matrix (I 1) (I 1) ℂ) i j‖^2
theorem graph (G:Graph N d) (η γ a C:ℝ) (hd:3≤d) (hη:0<η) (l R:ℕ):
    let r:=radius d γ η
    let P:=fun H:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (H:LocalLaw.RegularGraph N d)
    let E:=err d r η (error a C d N l (param d η))
    let B:=(error a C d N l (param d η)+finiteReferenceConstant d)/factor d
    r≤l→4*l+1≤R→ good R G→P G→E≤1/16→0≤B→∀ i j:I 1,
    (𝔼 e:OrientedEdge G,cost G η i j e)≤
      8192*(1+B)^2*(graphScore G η r+edgeScore G η P R)+(B+1)^2*point G γ η:=by
  intro r P E B hr hR hg hp hE hB i j
  let mask:=fun e:OrientedEdge G=>T G r e.1 e.2.val
  have hraw(e:OrientedEdge G)(i j:I 1):‖old G (edgeSite e) η i j‖≤B:=by
    rw [old,Vu.DefectActualPairedCompletion.comp_apply];exact literal_global G hd η hη a C l R hR hg hp _ _
  have hK:=tree_entry (center d η) (g d η) (center_norm d η hd hη) (cavity_norm d η hd hη) i j
  have hbad(e:OrientedEdge G):cost G η i j e≤(B+1)^2:=by
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_sub_le ..).trans (add_le_add (hraw e i j) hK)
  have hrow(e:OrientedEdge G):cost G η i j e≤
      (if mask e then cost G η i j e else 0)+(B+1)^2*Vu.DefectActualNormalizedFirstVariance.bad G r e.1:=by
    by_cases ht:mask e
    · rw [if_pos ht];apply le_add_of_nonneg_right;apply mul_nonneg (sq_nonneg _);unfold Vu.DefectActualNormalizedFirstVariance.bad;split <;> norm_num
    · have hn:¬(graphBall G.val e.1 (r+2)).IsTree:=fun hh=>ht (local_clean G r _ _ e.2.property hh).1
      rw [if_neg ht,Vu.DefectActualNormalizedFirstVariance.bad,if_neg hn,mul_one,zero_add];exact hbad e
  have he:=Finset.expect_le_expect (s:=Finset.univ) (fun e _=>hrow e)
  simp only [Finset.expect_add_distrib,←Finset.mul_expect] at he
  have hb:(𝔼 e:OrientedEdge G,Vu.DefectActualNormalizedFirstVariance.bad G r e.1)=point G γ η:=vertices G (by omega) _
  rw [hb] at he
  have hcmp:avg G (Vu.DefectActualPhysicalForcingBudget.score G ((η:ℂ)*Complex.I) (T G r))≤edgeScore G η P R:=by
    apply Finset.expect_le_expect;intro e _
    by_cases ht:T G r e.1 e.2.val
    · have hc:=old_ok G r l R η a C hd hη hr hR hg hp e ht hE
      simp only [Vu.DefectActualPhysicalForcingBudget.score,if_pos ht,if_pos (show good R G ∧ P G ∧ ownClose G e η (center d η) (g d η) from ⟨hg,hp,hc⟩),Vu.DefectActualBondGraphIdentity.off G e η,le_rfl]
    · simp only [Vu.DefectActualPhysicalForcingBudget.score,if_neg ht];split <;> positivity
  exact he.trans (add_le_add_right ((Vu.DefectActualMeanOldEdgeVariance.actual G η B hd hη hB r (fun e _=>hraw e) i j).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hcmp _) (by positivity))) _)
#print axioms graph
end Vu.DefectActualUnclippedOldBlock
