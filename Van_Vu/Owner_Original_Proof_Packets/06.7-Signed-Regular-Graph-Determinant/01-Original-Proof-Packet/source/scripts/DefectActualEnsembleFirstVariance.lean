import scripts.DefectActualNormalizedFirstVariance
import scripts.DefectActualNativeRootEnergy
import scripts.DefectActualOrdinaryTailBudget
/-! Lift same-graph coercivity to the true uniform graph ensemble.
All exclusions have linear probability costs; there is no assumed
independence of adjacent branches or pointwise inverse bound off event. -/
noncomputable section
open Filter Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualNormalizedFirstVariance Vu.DefectActualDirectedEnergyAbsorb Vu.DefectActualPhysicalForcingBudget
  Vu.DefectActualGraphFirstVariance Vu.DefectActualRegularSwitchLaw Vu.DefectActualSourceDirectedCaps
  Vu.DefectActualCappedEdgeMoment Vu.DefectActualBondGraphIdentity Vu.DefectActualTreeCavityNormalization
  Vu.DefectActualLiteralSourceCaps Vu.DefectActualHYMarkedDeletion Vu.DefectKestenMcKayCavityGlue
  Vu.DefectActualBicyclicFlux Vu.DefectActualLocalStarScale Vu.DefectActualOrdinaryTailBudget
namespace Vu.DefectActualEnsembleFirstVariance
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def graphScore (G:Graph N d) (η:ℝ) (r:ℕ):ℝ:=
   avg G (fun u v=>‖xfield G η (T G r) u v‖^2)
def rootScore (G:Graph N d) (η:ℝ):ℝ:=
   𝔼 u:Fin N,Vu.DefectActualSingleRootEnergy.energy G ((η:ℂ)*Complex.I) u
def edgeScore (G:Graph N d) (η:ℝ) (P:Graph N d→Prop) (R:ℕ):ℝ:=
   𝔼 e:OrientedEdge G,if good R G ∧ P G ∧ ownClose G e η (center d η) (g d η) then ‖cavity G e η‖^2 else 0
def point (G:Graph N d) (γ η:ℝ):ℝ:=𝔼 u:Fin N,Vu.DefectActualNormalizedFirstVariance.bad G (radius d γ η) u
theorem base_bad (hN:0<N) (hd:0<d) (γ η:ℝ):
    (𝔼 G:Graph N d,point G γ η)≤Vu.DefectActualCommonStarScale.bad N d 1 γ η:=by
  haveI:Nonempty (Fin N):=⟨⟨0,hN⟩⟩
  apply Finset.expect_le_expect;intro G _
  let r:=radius d γ η
  have hp(u v:Fin N):Vu.DefectActualNormalizedFirstVariance.bad G r u≤fail G r u v:=by
    by_cases h:(graphBall G.val u (r+2)).IsTree
    · simp only [Vu.DefectActualNormalizedFirstVariance.bad,if_pos h,fail];split <;> norm_num
    · simp [Vu.DefectActualNormalizedFirstVariance.bad,fail,Vu.DefectActualOrdinaryHYGeometry.pairOK,h]
  have h₁:=Finset.expect_le_expect (s:=Finset.univ) (fun u _=>Finset.expect_le_expect (s:=Finset.univ) (fun v _=>hp u v))
  simp only [Fintype.expect_const] at h₁
  exact h₁.trans (single G r hN hd)
theorem actual (hN:0<N) (d₃:3≤d) (η γ a C:ℝ) (hη:0<η) (l R:ℕ):
    let r:=radius d γ η
    let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
    let E:=err d r η (error a C d N l (param d η))
    let δ:=16*E
    let F:=Vu.DefectActualNativeNBInverse.factor d
    let Z:=(1+(d:ℝ))^2*δ^2
    r≤l→4*l+1≤R→E≤1/16→0≤δ→δ≤1→2*δ≤‖g d η‖→F*(2*δ^2)*(d:ℝ)^2≤1/2→
    (𝔼 G:Graph N d,if good R G ∧ P G then graphScore G η r else 0)≤
      2*F*(weight d*2*((d:ℝ)^2*(𝔼 G:Graph N d,if good R G then rootScore G η else 0)+
          (d:ℝ)^2*(𝔼 G:Graph N d,edgeScore G η P R))+Z*Vu.DefectActualCommonStarScale.bad N d 1 γ η)+
      δ^2*Vu.DefectActualTwoSidedStarBudget.mass (fun G:Graph N d=>good R G ∧ ¬Vu.DefectActualComplexNBInverse.good G):=by
  intro r P E δ F Z hr hR hsmall hδ hδ1 hlow habs
  let A:=fun G:Graph N d=>if good R G then rootScore G η else 0
  let V:=fun G:Graph N d=>edgeScore G η P R
  let W:=fun G:Graph N d=>point G γ η
  let B:=fun G:Graph N d=>if good R G ∧ ¬Vu.DefectActualComplexNBInverse.good G then (1:ℝ) else 0
  let Z₀:=fun G:Graph N d=>2*F*(weight d*2*((d:ℝ)^2*A G+(d:ℝ)^2*V G)+Z*W G)
  have hZ:0≤Z:=by dsimp only [Z];positivity
  have hF:0≤F:=by unfold F Vu.DefectActualNativeNBInverse.factor;positivity
  have hW:0≤weight d:=by unfold weight;positivity
  have ha(G:Graph N d):0≤A G:=by
    unfold A;split
    · apply Finset.expect_nonneg;intro u _;apply Finset.sum_nonneg;intro x _;apply Finset.sum_nonneg;intro y _;split <;> first | exact le_rfl | exact Vu.DefectActualTruncatedSelfEnergy.nonneg _
    · exact le_rfl
  have hv(G:Graph N d):0≤V G:=Finset.expect_nonneg (fun e _=>by split <;> positivity)
  have hw(G:Graph N d):0≤W G:=Finset.expect_nonneg (fun u _=>by unfold Vu.DefectActualNormalizedFirstVariance.bad;split <;> norm_num)
  have hZ₀(G:Graph N d):0≤Z₀ G:=by
    have h₁:=ha G;have h₂:=hv G;have h₃:=hw G;dsimp only [Z₀];positivity
  have row(G:Graph N d):(if good R G ∧ P G then graphScore G η r else 0)≤Z₀ G+δ^2*B G:=by
    by_cases hg:good R G ∧ P G
    · rw [if_pos hg]
      have hs:2*(2*E)≤1/2:=by linarith
      by_cases hn:Vu.DefectActualComplexNBInverse.good G
      · have ho:=full G d₃ hN r l R η a C hη hr hR hg.1 hg.2 hn hs hδ hδ1 hlow habs
        have hcmp:avg G (score G ((η:ℂ)*Complex.I) (T G r))≤V G:=by
          apply Finset.expect_le_expect;intro e _
          by_cases ht:T G r e.1 e.2.val
          · have hO:=old_ok G r l R η a C d₃ hη hr hR hg.1 hg.2 e ht hsmall
            simp only [score,if_pos ht,if_pos (show good R G ∧ P G ∧ ownClose G e η (center d η) (g d η) from ⟨hg.1,hg.2,hO⟩),off G e η,le_rfl]
          · simp only [score,if_neg ht];split <;> positivity
        have hB:B G=0:=if_neg (fun h=>h.2 hn)
        rw [hB,mul_zero,add_zero]
        dsimp only [Z₀,A];rw [if_pos hg.1]
        apply ho.trans;rw [one_pow,mul_one]
        exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hcmp (sq_nonneg _)) _) (mul_nonneg hW (by norm_num))) _) (mul_nonneg (by norm_num) hF)
      · have hB:B G=1:=if_pos ⟨hg.1,hn⟩
        rw [hB,mul_one];apply le_trans (b:=δ^2) _ (le_add_of_nonneg_left (hZ₀ G))
        have hcap:∀u v,T G r u v→‖Vu.DefectActualBondSelfEnergy.diag G ((η:ℂ)*Complex.I) u v-g d η‖≤δ:=
          (literal G r l R η a C d₃ hη hr hR hg.1 hg.2 hs hlow).1
        haveI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
        have hh(e:OrientedEdge G):‖xfield G η (T G r) e.1 e.2.val‖^2≤δ^2:=by
          by_cases ht:T G r e.1 e.2.val
          · simp only [xfield,if_pos ht];exact pow_le_pow_left₀ (norm_nonneg _) (hcap _ _ ht) 2
          · simp [xfield,ht,sq_nonneg]
        have hi:=Finset.expect_le_expect (s:=Finset.univ) (fun e _=>hh e)
        rwa [Fintype.expect_const] at hi
    · rw [if_neg hg];apply add_nonneg (hZ₀ G) (mul_nonneg (sq_nonneg _) _)
      unfold B;split <;> norm_num
  have hh:=Finset.expect_le_expect (s:=Finset.univ) (fun G _=>row G)
  simp only [Z₀,Finset.expect_add_distrib,←Finset.mul_expect] at hh
  have hid:(𝔼 G:Graph N d,B G)=Vu.DefectActualTwoSidedStarBudget.mass (fun G:Graph N d=>good R G ∧ ¬Vu.DefectActualComplexNBInverse.good G):=by
    apply Finset.expect_congr rfl;intro G _
    by_cases hp:good R G ∧ ¬Vu.DefectActualComplexNBInverse.good G <;> simp only [B,hp,if_true,if_false]
  rw [hid] at hh
  apply hh.trans
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left (base_bad (d:=d) hN (by omega) γ η) hZ) _) (mul_nonneg (by norm_num) hF)
#print axioms base_bad
#print axioms actual
end Vu.DefectActualEnsembleFirstVariance
