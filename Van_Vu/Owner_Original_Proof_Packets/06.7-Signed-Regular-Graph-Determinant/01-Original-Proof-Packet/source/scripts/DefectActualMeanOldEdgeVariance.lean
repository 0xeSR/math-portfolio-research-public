import scripts.DefectActualBondReinsertionVariance
import scripts.DefectActualNormalizedFirstVariance
/-! The capped old block entry fluctuation on a uniform oriented edge
is bounded by exactly two averaged physical diagonal scores and exactly
two same-bond offdiagonal scores. Reversing orientation does not require
any symmetry assumption on the individual graph. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualPairedCompletion
 Vu.DefectActualRegularSwitchLaw Vu.DefectActualCappedEdgeMoment Vu.DefectActualSimpleSwitchRatio
 Vu.DefectActualBondReinsertionVariance Vu.DefectActualPhysicalForcingBudget Vu.DefectActualBondSelfEnergy
 Vu.DefectActualSourceDirectedCaps Vu.DefectActualNormalizedFirstVariance Vu.DefectActualDirectedEnergyAbsorb
 Vu.DefectActualStarDirectedRecurrence Vu.DefectActualNonbacktrackingCavity Vu.DefectActualTreeCavityNormalization
 Vu.DefectKestenMcKayCavityGlue Vu.DefectActualManyEdgeCompletion Vu.DefectActualSameMateMean
namespace Vu.DefectActualMeanOldEdgeVariance
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
local notation "Iₑ" => I 1
local notation "a₀" => ((0,false):Iₑ)
local notation "a₁" => ((0,true):Iₑ)
theorem physical (G:Graph N d) (η:ℝ) (e:OrientedEdge G) (i j:Iₑ):
    cut G (edgeSite e) η i j=cutR G ((η:ℂ)*Complex.I) e.1 e.2.val (edgeSite e i) (edgeSite e j):=by
  have hf:edges (site e)=bond (edgeSite e):=rfl
  have hM:spectralMatrix (G.val.adjMatrix ℂ-bond (edgeSite e)) ((η:ℂ)*Complex.I)=shifted G η-bond (edgeSite e):=by
    change G.val.adjMatrix ℂ-bond (edgeSite e)-((η:ℂ)*Complex.I) • 1=G.val.adjMatrix ℂ-((η:ℂ)*Complex.I) • 1-bond (edgeSite e)
    abel
  rw [cutR,Vu.DefectActualBondGraphIdentity.matrix G e,hf,green,hM,cut,Vu.DefectActualPairedCompletion.comp_apply]
theorem flip (G:Graph N d) (z:ℂ) (u v:Fin N):cutR G z u v=cutR G z v u:=by
  unfold cutR;rw [exchange G u v]
theorem delta (G:Graph N d) (η:ℝ) (e:OrientedEdge G):
    let z:=(η:ℂ)*Complex.I
    let a:=e.1;let b:=e.2.val;let h:=g d η
    errSum (cut G (edgeSite e) η) h=
      ‖diag G z a b-h‖^2+‖diag G z b a-h‖^2+
      ‖cutR G z a b a b‖^2+‖cutR G z b a b a‖^2:=by
  intro z a b h
  simp only [errSum,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Fintype.sum_prod_type,
    Fintype.sum_bool,Fin.sum_univ_one,physical G η e]
  simp only [edgeSite,Bool.false_eq_true,if_false,if_true,Prod.mk.injEq,true_and,reduceCtorEq,mul_one,mul_zero,sub_zero]
  change _=‖cutR G z a b a a-h‖^2+‖cutR G z b a b b-h‖^2+‖cutR G z a b a b‖^2+‖cutR G z b a b a‖^2
  rw [←flip G z a b];dsimp only [z,a,b,h];ring
theorem Trev (G:Graph N d) (r:ℕ) (a b:Fin N):T G r a b↔T G r b a:=by
  constructor <;> rintro ⟨ha,ht,ht'⟩ <;> exact ⟨ha.symm,ht',ht⟩
theorem avg_rev (G:Graph N d) (f:Fin N→Fin N→ℝ):avg G (fun i j=>f j i)=avg G f:=by
  rw [orientation,orientation];congr 1;exact neighbor_swap G f
theorem actual (G:Graph N d) (η B:ℝ) (hd:3≤d) (hη:0<η) (hB:0≤B) (r:ℕ)
    (hb:∀e:OrientedEdge G,T G r e.1 e.2.val→∀i j,‖old G (edgeSite e) η i j‖≤B) (i j:Iₑ):
    (𝔼 e:OrientedEdge G,if T G r e.1 e.2.val then ‖(old G (edgeSite e) η-K₀ (center d η) (g d η):M Iₑ) i j‖^2 else 0)≤
       8192*(1+B)^2*(avg G (fun a b=>‖xfield G η (T G r) a b‖^2)+avg G (Vu.DefectActualPhysicalForcingBudget.score G ((η:ℂ)*Complex.I) (T G r))):=by
  let z:=(η:ℂ)*Complex.I
  let X:=fun a b=>‖xfield G η (T G r) a b‖^2;let S:=Vu.DefectActualPhysicalForcingBudget.score G z (T G r)
  let M₀:=4096*(1+B)^2
  have hrow(e:OrientedEdge G):(if T G r e.1 e.2.val then ‖(old G (edgeSite e) η-K₀ (center d η) (g d η):M Iₑ) i j‖^2 else 0)≤
      M₀*(X e.1 e.2.val+X e.2.val e.1+S e.1 e.2.val+S e.2.val e.1):=by
    by_cases ht:T G r e.1 e.2.val
    · have hr: T G r e.2.val e.1:=(Trev G r _ _).mp ht
      simp only [X,S,xfield,Vu.DefectActualPhysicalForcingBudget.score,if_pos ht,if_pos hr]
      have hw:=Vu.DefectActualBondReinsertionVariance.actual G η B hd hη hB e (hb e ht) i j
      rw [delta G η e] at hw;exact hw
    · have hr: ¬T G r e.2.val e.1:=fun h=>ht ((Trev G r _ _).mpr h)
      simp [X,S,xfield,Vu.DefectActualPhysicalForcingBudget.score,ht,hr]
  have hw:=Finset.expect_le_expect (s:=Finset.univ) (fun e _=>hrow e)
  simp only [Finset.expect_add_distrib,←Finset.mul_expect] at hw
  change _≤M₀*(avg G X+avg G (fun i j=>X j i)+avg G S+avg G (fun i j=>S j i)) at hw
  rw [avg_rev G X,avg_rev G S] at hw
  exact hw.trans_eq (by dsimp only [M₀,X,S,z];ring)
#print axioms physical
#print axioms delta
#print axioms actual
end Vu.DefectActualMeanOldEdgeVariance
